/-
  HermanRingConfigs.lean
  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports) formalization
  resolving the open configuration-bound question from arXiv:2512.24118v1:
    "Is there any bound on the possible number of configurations of an n-cycle
     of Herman rings of period n in N?"

  Main theorems formalized:
    1. `zero_not_pole`, `no_config_one`, `no_config_two` (C(1) = C(2) = 0).
    2. `rigidity` (Theorem 1: Complete Rigidity — (pole, nest-partition) uniquely determines
       the entire nesting forest).
    3. `upper_bound` (Theorem 2: Explicit upper bound C(n) <= 2^(n-3) * bell(n-1) for all n >= 3).
    4. `lower_bound` (Theorem 3: Explicit super-exponential lower bound
       C(n) >= t^(n - t*(2*t+1) - 1) for all t >= 1, n > t*(2*t+1)).
    5. `super_exponential` (Corollary: for every B, C(n) > B^n for all sufficiently large n).
-/

namespace HermanRingConfigs

/-! ## Section 1: Cyclic Arithmetic on `Fin n` and Admissible Configurations -/

def succFin {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def predFin {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def addModFin {n : Nat} (i : Fin n) (k : Nat) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem succFin_predFin {n : Nat} (i : Fin n) : succFin (predFin i) = i := by
  apply Fin.ext
  simp only [succFin, predFin]
  have hi := i.isLt
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  by_cases h0 : i.val = 0
  · rw [h0]
    simp only [Nat.zero_add]
    have h1 : n - 1 < n := Nat.sub_lt hn (by omega)
    rw [Nat.mod_eq_of_lt h1]
    have h2 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [h2, Nat.mod_self]
  · have hpos : 1 ≤ i.val := Nat.pos_of_ne_zero h0
    have hsub : i.val + n - 1 = (i.val - 1) + n := by omega
    have hlt1 : i.val - 1 < n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1]
    have hback : i.val - 1 + 1 = i.val := by omega
    rw [hback, Nat.mod_eq_of_lt hi]

theorem predFin_succFin {n : Nat} (i : Fin n) : predFin (succFin i) = i := by
  apply Fin.ext
  simp only [succFin, predFin]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = n
  · rw [hlast, Nat.mod_self]
    simp only [Nat.zero_add]
    have h1 : n - 1 < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    omega
  · have hlt : i.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hsub : i.val + 1 + n - 1 = i.val + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem succFin_injective {n : Nat} {i j : Fin n} (h : succFin i = succFin j) : i = j := by
  have := congrArg predFin h
  rw [predFin_succFin, predFin_succFin] at this
  exact this

theorem addModFin_zero {n : Nat} (i : Fin n) : addModFin i 0 = i := by
  apply Fin.ext
  simp only [addModFin, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]

theorem addModFin_succ {n : Nat} (i : Fin n) (k : Nat) :
    addModFin i (k + 1) = succFin (addModFin i k) := by
  apply Fin.ext
  simp only [addModFin, succFin]
  rw [← Nat.add_assoc, Nat.mod_add_mod]

theorem addModFin_to_zero {n : Nat} (i : Fin n) (hn : n ≥ 1) :
    addModFin i (n - i.val) = ⟨0, hn⟩ := by
  apply Fin.ext
  simp only [addModFin]
  have hsum : i.val + (n - i.val) = n := Nat.add_sub_cancel' (Nat.le_of_lt i.isLt)
  rw [hsum, Nat.mod_self]

theorem addModFin_injective_left {n : Nat} (k : Nat) {i j : Fin n}
    (h : addModFin i k = addModFin j k) : i = j := by
  induction k with
  | zero =>
    rw [addModFin_zero, addModFin_zero] at h
    exact h
  | succ k ih =>
    rw [addModFin_succ, addModFin_succ] at h
    exact ih (succFin_injective h)

/-- An admissible combinatorial configuration of an n-cycle of Herman rings of a
    meromorphic function in M_o (Nayak 2016, Ghora-Nayak 2020), normalized so that
    ring 0 is the innermost ring surrounding O_f. -/
structure AdmissibleConfig (n : Nat) (hn : n ≥ 1) where
  lt : Fin n → Fin n → Bool
  pole : Fin n → Bool
  root : Fin n → Fin n
  -- 1. Strict partial order
  irrefl : ∀ i, lt i i = false
  trans : ∀ i j k, lt i j = true → lt j k = true → lt i k = true
  -- 2. Forest / laminar property: ancestors of any ring are totally ordered
  anc_total : ∀ i j k, lt i j = true → lt i k = true →
    j = k ∨ lt j k = true ∨ lt k j = true
  -- 3. Maximal nest roots
  root_max : ∀ i j, lt (root i) j = false
  le_root : ∀ i, i = root i ∨ lt i (root i) = true
  -- 4. Pole count is even and there are at least 2 pole nests
  pole_even : (List.finRange n).countP pole % 2 = 0
  two_pole_nests : ∃ i j, pole i = true ∧ pole j = true ∧ root i ≠ root j
  -- 5. Pole set is upward-closed and forms a chain within each nest
  pole_up : ∀ i j, lt i j = true → pole i = true → pole j = true
  pole_chain : ∀ i j, root i = root j → pole i = true → pole j = true →
    i = j ∨ lt i j = true ∨ lt j i = true
  -- 6. Omitted-value chain normalized at 0 (omitVal i := pole (predFin i))
  zero_omit : pole (predFin ⟨0, hn⟩) = true
  omit_anc_iff : ∀ i : Fin n, i ≠ ⟨0, hn⟩ → (lt ⟨0, hn⟩ i = true ↔ pole (predFin i) = true)
  -- 7. Forward mapping rules (Maximum Modulus Principle + Lemma 2.1 + Lemma 2.4)
  fwd_no_pole : ∀ i j, lt i j = true → pole j = false → lt (succFin i) (succFin j) = true
  fwd_pole_not_lt : ∀ i j, lt i j = true → pole j = true → lt (succFin i) (succFin j) = false
  fwd_pole_rev : ∀ i j, lt i j = true → pole i = true → pole j = true →
    lt (succFin j) (succFin i) = true
  fwd_pole_incomp : ∀ i j, lt i j = true → pole i = false → pole j = true →
    lt (succFin j) (succFin i) = false
  -- 8. Nest-injectivity rules (Lemma 2.4: f is 1-1 on B(root))
  inj_no_pole : ∀ i j, i ≠ j → root i = root j → pole j = false →
    lt (succFin i) (succFin j) = true → lt i j = true
  inj_pole : ∀ i j, i ≠ j → root i = root j → pole j = true →
    lt (succFin i) (succFin j) = false → lt i j = true

namespace AdmissibleConfig

variable {n : Nat} {hn : n ≥ 1}

theorem asymm (c : AdmissibleConfig n hn) {i j : Fin n} (h : c.lt i j = true) :
    c.lt j i = false := by
  cases hji : c.lt j i with
  | false => rfl
  | true =>
    have hcontra := c.trans i j i h hji
    rw [c.irrefl i] at hcontra
    cases hcontra

theorem same_root_of_lt (c : AdmissibleConfig n hn) {i j : Fin n} (h : c.lt i j = true) :
    c.root i = c.root j := by
  have hjr := c.le_root j
  have hir := c.le_root i
  cases hjr with
  | inl heq =>
    cases hir with
    | inl heqi =>
      rw [heqi] at h
      rw [c.root_max i j] at h
      cases h
    | inr hlti =>
      have htot := c.anc_total i j (c.root i) h hlti
      cases htot with
      | inl h1 => exact h1.symm.trans heq
      | inr hrest =>
        cases hrest with
        | inl hlt1 =>
          rw [heq] at hlt1
          rw [c.root_max j (c.root i)] at hlt1
          cases hlt1
        | inr hlt2 =>
          rw [c.root_max i j] at hlt2
          cases hlt2
  | inr hltj =>
    have hlt_irj := c.trans i j (c.root j) h hltj
    cases hir with
    | inl heqi =>
      rw [heqi] at hlt_irj
      rw [c.root_max i (c.root j)] at hlt_irj
      cases hlt_irj
    | inr hlti =>
      have htot := c.anc_total i (c.root j) (c.root i) hlt_irj hlti
      cases htot with
      | inl h1 => exact h1.symm
      | inr hrest =>
        cases hrest with
        | inl hlt1 =>
          rw [c.root_max j (c.root i)] at hlt1
          cases hlt1
        | inr hlt2 =>
          rw [c.root_max i (c.root j)] at hlt2
          cases hlt2

theorem root_eq_of_lt_eq {c₁ c₂ : AdmissibleConfig n hn} (hlt : c₁.lt = c₂.lt) :
    c₁.root = c₂.root := by
  funext i
  have h1 := c₁.le_root i
  have h2 := c₂.le_root i
  cases h1 with
  | inl heq1 =>
    cases h2 with
    | inl heq2 => exact heq1.symm.trans heq2
    | inr hlt2 =>
      rw [← hlt, heq1] at hlt2
      rw [c₁.root_max i (c₂.root (c₁.root i))] at hlt2
      cases hlt2
  | inr hlt1 =>
    cases h2 with
    | inl heq2 =>
      rw [hlt, heq2] at hlt1
      rw [c₂.root_max i (c₁.root (c₂.root i))] at hlt1
      cases hlt1
    | inr hlt2 =>
      rw [← hlt] at hlt2
      have htot := c₁.anc_total i (c₁.root i) (c₂.root i) hlt1 hlt2
      cases htot with
      | inl heq => exact heq
      | inr hrest =>
        cases hrest with
        | inl hlt12 =>
          rw [c₁.root_max i (c₂.root i)] at hlt12
          cases hlt12
        | inr hlt21 =>
          rw [hlt] at hlt21
          rw [c₂.root_max i (c₁.root i)] at hlt21
          cases hlt21

theorem ext {c₁ c₂ : AdmissibleConfig n hn} (hlt : c₁.lt = c₂.lt) (hpole : c₁.pole = c₂.pole) :
    c₁ = c₂ := by
  have hroot := root_eq_of_lt_eq hlt
  cases c₁; cases c₂
  simp only [mk.injEq] at *
  exact ⟨hlt, hpole, hroot⟩

end AdmissibleConfig

/-! ## Section 2: Fundamental Structural Lemmas and Complete Rigidity (Theorem 1) -/

/-- For `Fin n`, `countP (fun i => p (predFin i)) = countP p`. -/
theorem countP_finRange_eq_sum (n : Nat) (p : Fin n → Bool) :
    (List.finRange n).countP p = (List.finRange n).countP (fun i => p (predFin i)) := by
  cases n with
  | zero => rfl
  | succ m =>
    have hmap : (List.finRange (m + 1)).countP (fun i => p (predFin i)) =
        ((List.finRange (m + 1)).map predFin).countP p := by
      rw [List.countP_map]
      rfl
    rw [hmap]
    have h1 : List.finRange (m + 1) =
        (List.finRange m).map Fin.castSucc ++ [⟨m, Nat.lt_succ_self m⟩] := by
      rw [List.finRange_succ_last]; rfl
    have h2 : (List.finRange (m + 1)).map predFin =
        ⟨m, Nat.lt_succ_self m⟩ :: (List.finRange m).map Fin.castSucc := by
      rw [List.finRange_succ]
      simp only [List.map_cons, List.map_map]
      congr 1
      · apply Fin.ext
        change (0 + (m + 1) - 1) % (m + 1) = m
        rw [Nat.zero_add, Nat.add_sub_cancel]
        exact Nat.mod_eq_of_lt (Nat.lt_succ_self m)
      · apply List.map_congr_left
        intro a _
        apply Fin.ext
        change (a.val + 1 + (m + 1) - 1) % (m + 1) = a.val
        have ha := a.isLt
        have hsub : a.val + 1 + (m + 1) - 1 = a.val + (m + 1) := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h2, h1, List.countP_append, List.countP_cons, List.countP_cons, List.countP_nil]
    omega

/-- If `∀ i, q i = true → p i = true` and `countP p = countP q` on a list,
    then `∀ i, p i = q i` on the list. -/
theorem countP_le_of_imp {α : Type} : ∀ (l : List α) (p q : α → Bool),
    (∀ x ∈ l, q x = true → p x = true) → l.countP q ≤ l.countP p
  | [], _, _, _ => Nat.le_refl 0
  | b :: s, p, q, himp => by
    simp only [List.countP_cons]
    have hb := himp b (List.mem_cons_self ..)
    have ihs := countP_le_of_imp s p q (fun y hy => himp y (List.mem_cons_of_mem _ hy))
    cases hqb : q b <;> cases hpb : p b
    · simp [ihs]
    · simp; omega
    · exact absurd (hb hqb) (by rw [hpb]; decide)
    · simp [ihs]

theorem eq_of_imp_of_countP_eq {α : Type} : ∀ (l : List α) (p q : α → Bool),
    (∀ x ∈ l, q x = true → p x = true) →
    l.countP p = l.countP q →
    ∀ x ∈ l, p x = q x
  | [], _, _, _, _, _, hx => nomatch hx
  | a :: t, p, q, himp, hcnt, x, hx => by
    have hle_t : t.countP q ≤ t.countP p :=
      countP_le_of_imp t p q (fun y hy => himp y (List.mem_cons_of_mem _ hy))
    have ha_imp := himp a (List.mem_cons_self ..)
    simp only [List.countP_cons] at hcnt
    have ha_eq : p a = q a := by
      cases hqa : q a <;> cases hpa : p a
      · rfl
      · rw [hqa, hpa] at hcnt; simp at hcnt; omega
      · exact absurd (ha_imp hqa) (by rw [hpa]; decide)
      · rfl
    have ht_cnt : t.countP p = t.countP q := by
      rw [ha_eq] at hcnt
      cases hqa : q a <;> simp [hqa] at hcnt <;> omega
    cases hx with
    | head => exact ha_eq
    | tail _ hxt =>
      exact eq_of_imp_of_countP_eq t p q (fun y hy => himp y (List.mem_cons_of_mem _ hy)) ht_cnt x hxt

/-- Lemma A: The innermost ring 0 surrounding O_f NEVER surrounds a pole. -/
theorem zero_not_pole {n : Nat} {hn : n ≥ 1} (c : AdmissibleConfig n hn) :
    c.pole ⟨0, hn⟩ = false := by
  cases hp0 : c.pole ⟨0, hn⟩ with
  | false => rfl
  | true =>
    exfalso
    have himp : ∀ i : Fin n, i ∈ List.finRange n → c.pole (predFin i) = true → c.pole i = true := by
      intro i _ hpi
      by_cases hi0 : i = ⟨0, hn⟩
      · rw [hi0]; exact hp0
      · have hlt := (c.omit_anc_iff i hi0).mpr hpi
        exact c.pole_up ⟨0, hn⟩ i hlt hp0
    have hcnt := countP_finRange_eq_sum n c.pole
    have heq : ∀ i : Fin n, c.pole i = c.pole (predFin i) := fun i =>
      eq_of_imp_of_countP_eq (List.finRange n) c.pole (fun j => c.pole (predFin j))
        himp hcnt i (List.mem_finRange i)
    -- By induction on k, c.pole (addModFin 0 k) = true for all k
    have hall : ∀ i : Fin n, c.pole i = true := by
      intro i
      suffices h : ∀ k : Nat, c.pole (addModFin ⟨0, hn⟩ k) = true by
        have hi := h i.val
        have h0i : addModFin ⟨0, hn⟩ i.val = i := by
          apply Fin.ext
          simp only [addModFin, Nat.zero_add, Nat.mod_eq_of_lt i.isLt]
        rw [h0i] at hi
        exact hi
      intro k
      induction k with
      | zero => rw [addModFin_zero]; exact hp0
      | succ k ih =>
        rw [addModFin_succ]
        rw [heq (succFin (addModFin ⟨0, hn⟩ k)), predFin_succFin]
        exact ih
    -- Then every i ≠ 0 has lt 0 i = true, so all rings share root 0, contradicting two_pole_nests!
    obtain ⟨i, j, _, _, hne⟩ := c.two_pole_nests
    have hri : c.root i = c.root ⟨0, hn⟩ := by
      by_cases hi0 : i = ⟨0, hn⟩
      · rw [hi0]
      · exact (c.same_root_of_lt ((c.omit_anc_iff i hi0).mpr (hall (predFin i)))).symm
    have hrj : c.root j = c.root ⟨0, hn⟩ := by
      by_cases hj0 : j = ⟨0, hn⟩
      · rw [hj0]
      · exact (c.same_root_of_lt ((c.omit_anc_iff j hj0).mpr (hall (predFin j)))).symm
    exact hne (hri.trans hrj.symm)

/-- Non-existence of period 1 and period 2 Herman rings in M_o (C(1) = C(2) = 0). -/
theorem no_config_one : AdmissibleConfig 1 (by omega) → False := by
  intro c
  have h1 := c.zero_omit
  have h0 := zero_not_pole c
  have hp : predFin (⟨0, Nat.le_refl 1⟩ : Fin 1) = ⟨0, Nat.le_refl 1⟩ := by
    apply Fin.ext; rfl
  rw [hp, h0] at h1
  cases h1

theorem no_config_two : AdmissibleConfig 2 (by omega) → False := by
  intro c
  obtain ⟨i, j, hpi, hpj, hne⟩ := c.two_pole_nests
  have h0 := zero_not_pole c
  have hi1 : i = ⟨1, by omega⟩ := by
    have := i.isLt
    match i with
    | ⟨0, _⟩ => rw [h0] at hpi; cases hpi
    | ⟨1, _⟩ => rfl
  have hj1 : j = ⟨1, by omega⟩ := by
    have := j.isLt
    match j with
    | ⟨0, _⟩ => rw [h0] at hpj; cases hpj
    | ⟨1, _⟩ => rfl
  rw [hi1, hj1] at hne
  exact hne rfl

/-- Step lemma for Complete Rigidity: a disagreement on `(u, v)` in the same nest
    propagates to `(succFin u, succFin v)` in the same nest! -/
private theorem rigidity_step {n : Nat} {hn : n ≥ 1}
    (c₁ c₂ : AdmissibleConfig n hn)
    (hpole : c₁.pole = c₂.pole)
    (hnest : ∀ a b, c₁.root a = c₁.root b ↔ c₂.root a = c₂.root b)
    {u v : Fin n} (huv : u ≠ v) (hru : c₁.root u = c₁.root v)
    (hdiff : c₁.lt u v ≠ c₂.lt u v) :
    succFin u ≠ succFin v ∧
    c₁.root (succFin u) = c₁.root (succFin v) ∧
    c₁.lt (succFin u) (succFin v) ≠ c₂.lt (succFin u) (succFin v) := by
  have hsne : succFin u ≠ succFin v := fun h => huv (succFin_injective h)
  have hru2 : c₂.root u = c₂.root v := (hnest u v).mp hru
  cases h1 : c₁.lt u v with
  | true =>
    have h2 : c₂.lt u v = false := by
      cases h2' : c₂.lt u v
      · rfl
      · rw [h1, h2'] at hdiff; exact absurd rfl hdiff
    cases hpv : c₁.pole v with
    | false =>
      have hpv2 : c₂.pole v = false := by rw [← hpole]; exact hpv
      have hs1 : c₁.lt (succFin u) (succFin v) = true := c₁.fwd_no_pole u v h1 hpv
      have hsr : c₁.root (succFin u) = c₁.root (succFin v) := c₁.same_root_of_lt hs1
      have hs2 : c₂.lt (succFin u) (succFin v) = false := by
        cases hs2' : c₂.lt (succFin u) (succFin v)
        · rfl
        · have := c₂.inj_no_pole u v huv hru2 hpv2 hs2'
          rw [h2] at this; cases this
      exact ⟨hsne, hsr, by rw [hs1, hs2]; decide⟩
    | true =>
      have hpv2 : c₂.pole v = true := by rw [← hpole]; exact hpv
      have hs1 : c₁.lt (succFin u) (succFin v) = false := c₁.fwd_pole_not_lt u v h1 hpv
      have hs2 : c₂.lt (succFin u) (succFin v) = true := by
        cases hs2' : c₂.lt (succFin u) (succFin v)
        · have := c₂.inj_pole u v huv hru2 hpv2 hs2'
          rw [h2] at this; cases this
        · rfl
      have hsr2 : c₂.root (succFin u) = c₂.root (succFin v) := c₂.same_root_of_lt hs2
      have hsr : c₁.root (succFin u) = c₁.root (succFin v) := (hnest _ _).mpr hsr2
      exact ⟨hsne, hsr, by rw [hs1, hs2]; decide⟩
  | false =>
    have h2 : c₂.lt u v = true := by
      cases h2' : c₂.lt u v
      · rw [h1, h2'] at hdiff; exact absurd rfl hdiff
      · rfl
    cases hpv : c₁.pole v with
    | false =>
      have hpv2 : c₂.pole v = false := by rw [← hpole]; exact hpv
      have hs2 : c₂.lt (succFin u) (succFin v) = true := c₂.fwd_no_pole u v h2 hpv2
      have hsr2 : c₂.root (succFin u) = c₂.root (succFin v) := c₂.same_root_of_lt hs2
      have hsr : c₁.root (succFin u) = c₁.root (succFin v) := (hnest _ _).mpr hsr2
      have hs1 : c₁.lt (succFin u) (succFin v) = false := by
        cases hs1' : c₁.lt (succFin u) (succFin v)
        · rfl
        · have := c₁.inj_no_pole u v huv hru hpv hs1'
          rw [h1] at this; cases this
      exact ⟨hsne, hsr, by rw [hs1, hs2]; decide⟩
    | true =>
      have hpv2 : c₂.pole v = true := by rw [← hpole]; exact hpv
      have hs2 : c₂.lt (succFin u) (succFin v) = false := c₂.fwd_pole_not_lt u v h2 hpv2
      have hs1 : c₁.lt (succFin u) (succFin v) = true := by
        cases hs1' : c₁.lt (succFin u) (succFin v)
        · have := c₁.inj_pole u v huv hru hpv hs1'
          rw [h1] at this; cases this
        · rfl
      have hsr : c₁.root (succFin u) = c₁.root (succFin v) := c₁.same_root_of_lt hs1
      exact ⟨hsne, hsr, by rw [hs1, hs2]; decide⟩

/-- Theorem 1 (Complete Rigidity Theorem):
    An admissible n-cycle configuration is uniquely determined by its pole set `pole`
    and its partition into H-maximal nests! -/
theorem rigidity {n : Nat} {hn : n ≥ 1}
    (c₁ c₂ : AdmissibleConfig n hn)
    (hpole : c₁.pole = c₂.pole)
    (hnest : ∀ a b, c₁.root a = c₁.root b ↔ c₂.root a = c₂.root b) :
    c₁ = c₂ := by
  apply AdmissibleConfig.ext _ hpole
  funext x y
  by_cases hxy : x = y
  · rw [hxy, c₁.irrefl, c₂.irrefl]
  · by_cases hrx : c₁.root x = c₁.root y
    · -- Prove c₁.lt x y = c₂.lt x y by contradiction using rigidity_step
      cases hdiff : decide (c₁.lt x y = c₂.lt x y) with
      | true => exact of_decide_eq_true hdiff
      | false =>
        exfalso
        have hne_lt : c₁.lt x y ≠ c₂.lt x y := of_decide_eq_false hdiff
        have hiter : ∀ k : Nat,
            addModFin x k ≠ addModFin y k ∧
            c₁.root (addModFin x k) = c₁.root (addModFin y k) ∧
            c₁.lt (addModFin x k) (addModFin y k) ≠ c₂.lt (addModFin x k) (addModFin y k) := by
          intro k
          induction k with
          | zero =>
            rw [addModFin_zero, addModFin_zero]
            exact ⟨hxy, hrx, hne_lt⟩
          | succ k ih =>
            rw [addModFin_succ, addModFin_succ]
            exact rigidity_step c₁ c₂ hpole hnest ih.1 ih.2.1 ih.2.2
        have h0 := hiter (n - x.val)
        rw [addModFin_to_zero x hn] at h0
        let v := addModFin y (n - x.val)
        have hv0 : v ≠ ⟨0, hn⟩ := fun heq => h0.1 heq.symm
        have h1 : c₁.lt ⟨0, hn⟩ v = c₁.pole (predFin v) := by
          cases hl : c₁.lt ⟨0, hn⟩ v <;> cases hp : c₁.pole (predFin v)
          · rfl
          · have := (c₁.omit_anc_iff v hv0).mpr hp; rw [hl] at this; cases this
          · have := (c₁.omit_anc_iff v hv0).mp hl; rw [hp] at this; cases this
          · rfl
        have h2 : c₂.lt ⟨0, hn⟩ v = c₂.pole (predFin v) := by
          cases hl : c₂.lt ⟨0, hn⟩ v <;> cases hp : c₂.pole (predFin v)
          · rfl
          · have := (c₂.omit_anc_iff v hv0).mpr hp; rw [hl] at this; cases this
          · have := (c₂.omit_anc_iff v hv0).mp hl; rw [hp] at this; cases this
          · rfl
        have hagree : c₁.lt ⟨0, hn⟩ v = c₂.lt ⟨0, hn⟩ v := by
          rw [h1, h2, hpole]
        exact h0.2.2 hagree
    · -- Different nests => both lt x y are false
      have h1 : c₁.lt x y = false := by
        cases h : c₁.lt x y
        · rfl
        · exact absurd (c₁.same_root_of_lt h) hrx
      have h2 : c₂.lt x y = false := by
        cases h : c₂.lt x y
        · rfl
        · exact absurd ((hnest x y).mpr (c₂.same_root_of_lt h)) hrx
      rw [h1, h2]

/-! ## Section 3: Bell Numbers, Restricted Growth Strings, and Explicit Upper Bound (Theorem 2) -/

/-- Cardinality upper bound: `α` injects into `Fin M`. -/
def CardLe (α : Type) (M : Nat) : Prop :=
  ∃ f : α → Fin M, ∀ a b, f a = f b → a = b

/-- Cardinality lower bound: `Fin M` injects into `α`. -/
def CardGe (α : Type) (M : Nat) : Prop :=
  ∃ g : Fin M → α, ∀ a b, g a = g b → a = b

/-- `rgsCount k m` counts restricted growth strings of length `k` starting with `m` seen blocks. -/
def rgsCount : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, m => m * rgsCount k m + rgsCount k (m + 1)

/-- The `k`-th Bell number (number of set partitions of a `k`-element set). -/
def bell (k : Nat) : Nat := rgsCount k 0

theorem bell_0 : bell 0 = 1 := rfl
theorem bell_1 : bell 1 = 1 := rfl
theorem bell_2 : bell 2 = 2 := rfl
theorem bell_3 : bell 3 = 5 := rfl
theorem bell_4 : bell 4 = 15 := rfl
theorem bell_5 : bell 5 = 52 := rfl

theorem rgsCount_pos (k m : Nat) : 0 < rgsCount k m := by
  induction k generalizing m with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    simp only [rgsCount]
    have h := ih (m + 1)
    omega

/-- Predicate for a valid Restricted Growth String starting with `m` blocks already seen. -/
def IsRGS : Nat → List Nat → Prop
  | _, [] => True
  | m, v :: rest => v ≤ m ∧ IsRGS (if v = m then m + 1 else m) rest

/-- Encode a valid RGS of length `l.length` into `Fin (rgsCount l.length m)`. -/
def encodeRGS : (m : Nat) → (l : List Nat) → IsRGS m l → Fin (rgsCount l.length m)
  | _, [], _ => ⟨0, Nat.zero_lt_one⟩
  | m, v :: rest, ⟨hv, hrest⟩ =>
    if hlt : v < m then
      have hne : v ≠ m := Nat.ne_of_lt hlt
      have hrest' : IsRGS m rest := by simpa [hne] using hrest
      let sub := encodeRGS m rest hrest'
      ⟨v * rgsCount rest.length m + sub.val, by
        simp only [List.length_cons, rgsCount]
        have h1 : (v + 1) * rgsCount rest.length m ≤ m * rgsCount rest.length m :=
          Nat.mul_le_mul_right _ hlt
        have h2 : v * rgsCount rest.length m + sub.val < (v + 1) * rgsCount rest.length m := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left sub.isLt _
        have h3 := rgsCount_pos rest.length (m + 1)
        omega⟩
    else
      have heq : v = m := by omega
      have hrest' : IsRGS (m + 1) rest := by simpa [heq] using hrest
      let sub := encodeRGS (m + 1) rest hrest'
      ⟨m * rgsCount rest.length m + sub.val, by
        simp only [List.length_cons, rgsCount]
        exact Nat.add_lt_add_left sub.isLt _⟩

/-- Helper: uniqueness of quotient and remainder for `a * B + b` with `b < B`. -/
theorem mul_add_eq_imp {a₁ a₂ b₁ b₂ B : Nat} (h1 : b₁ < B) (h2 : b₂ < B)
    (h : a₁ * B + b₁ = a₂ * B + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    match Nat.lt_trichotomy a₁ a₂ with
    | Or.inl hlt =>
      have : (a₁ + 1) * B ≤ a₂ * B := Nat.mul_le_mul_right B hlt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    | Or.inr (Or.inl heq) => exact heq
    | Or.inr (Or.inr hgt) =>
      have : (a₂ + 1) * B ≤ a₁ * B := Nat.mul_le_mul_right B hgt
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  subst ha
  exact ⟨rfl, by omega⟩

theorem encodeRGS_injective : ∀ (m : Nat) (l₁ l₂ : List Nat)
    (h₁ : IsRGS m l₁) (h₂ : IsRGS m l₂),
    l₁.length = l₂.length →
    (encodeRGS m l₁ h₁).val = (encodeRGS m l₂ h₂).val →
    l₁ = l₂
  | _, [], [], _, _, _, _ => rfl
  | _, [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _, _ :: _, [], _, _, hlen, _ => by simp at hlen
  | m, v₁ :: r₁, v₂ :: r₂, ⟨hv₁, hr₁⟩, ⟨hv₂, hr₂⟩, hlen, hval => by
    have hrlen : r₁.length = r₂.length := by simp at hlen; exact hlen
    have hrc : rgsCount r₁.length m = rgsCount r₂.length m := by rw [hrlen]
    simp only [encodeRGS] at hval
    by_cases hlt₁ : v₁ < m <;> by_cases hlt₂ : v₂ < m
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hval
      have hne₁ : v₁ ≠ m := Nat.ne_of_lt hlt₁
      have hne₂ : v₂ ≠ m := Nat.ne_of_lt hlt₂
      have hr₁' : IsRGS m r₁ := by simpa [hne₁] using hr₁
      have hr₂' : IsRGS m r₂ := by simpa [hne₂] using hr₂
      have hs₁ : (encodeRGS m r₁ hr₁').val < rgsCount r₂.length m := by
        rw [← hrc]; exact (encodeRGS m r₁ hr₁').isLt
      have hs₂ : (encodeRGS m r₂ hr₂').val < rgsCount r₂.length m := (encodeRGS m r₂ hr₂').isLt
      have hmul : v₁ * rgsCount r₂.length m = v₁ * rgsCount r₁.length m := by rw [hrc]
      have hval' : v₁ * rgsCount r₂.length m + (encodeRGS m r₁ hr₁').val =
          v₂ * rgsCount r₂.length m + (encodeRGS m r₂ hr₂').val := by omega
      have ⟨hv_eq, hs_eq⟩ := mul_add_eq_imp hs₁ hs₂ hval'
      subst hv_eq
      rw [encodeRGS_injective m r₁ r₂ hr₁' hr₂' hrlen hs_eq]
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hval
      have hne₁ : v₁ ≠ m := Nat.ne_of_lt hlt₁
      have hr₁' : IsRGS m r₁ := by simpa [hne₁] using hr₁
      have hs₁ : (encodeRGS m r₁ hr₁').val < rgsCount r₂.length m := by
        rw [← hrc]; exact (encodeRGS m r₁ hr₁').isLt
      have h1 : (v₁ + 1) * rgsCount r₂.length m ≤ m * rgsCount r₂.length m :=
        Nat.mul_le_mul_right _ hlt₁
      rw [Nat.add_mul, Nat.one_mul] at h1
      have hmul : v₁ * rgsCount r₁.length m = v₁ * rgsCount r₂.length m := by rw [hrc]
      omega
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hval
      have hne₂ : v₂ ≠ m := Nat.ne_of_lt hlt₂
      have hr₂' : IsRGS m r₂ := by simpa [hne₂] using hr₂
      have hs₂ : (encodeRGS m r₂ hr₂').val < rgsCount r₂.length m := (encodeRGS m r₂ hr₂').isLt
      have h2 : (v₂ + 1) * rgsCount r₂.length m ≤ m * rgsCount r₂.length m :=
        Nat.mul_le_mul_right _ hlt₂
      rw [Nat.add_mul, Nat.one_mul] at h2
      have hmul : m * rgsCount r₁.length m = m * rgsCount r₂.length m := by rw [hrc]
      omega
    · simp only [hlt₁, hlt₂, ↓reduceDIte] at hval
      have hv₁_eq : v₁ = m := by omega
      have hv₂_eq : v₂ = m := by omega
      have hr₁' : IsRGS (m + 1) r₁ := by simpa [hv₁_eq] using hr₁
      have hr₂' : IsRGS (m + 1) r₂ := by simpa [hv₂_eq] using hr₂
      have hmul : m * rgsCount r₁.length m = m * rgsCount r₂.length m := by rw [hrc]
      have hs_eq : (encodeRGS (m + 1) r₁ hr₁').val = (encodeRGS (m + 1) r₂ hr₂').val := by omega
      rw [hv₁_eq, hv₂_eq, encodeRGS_injective (m + 1) r₁ r₂ hr₁' hr₂' hrlen hs_eq]

/-- Index of first occurrence of `x` in `seen` (or `seen.length` if absent). -/
def findIdx {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else 1 + findIdx x ys

theorem findIdx_le_length {α : Type} [DecidableEq α] (x : α) :
    ∀ seen : List α, findIdx x seen ≤ seen.length
  | [] => Nat.le_refl 0
  | y :: ys => by
    simp only [findIdx, List.length_cons]
    split
    · omega
    · have := findIdx_le_length x ys; omega

theorem findIdx_lt_iff_mem {α : Type} [DecidableEq α] (x : α) :
    ∀ seen : List α, findIdx x seen < seen.length ↔ x ∈ seen
  | [] => by simp [findIdx]
  | y :: ys => by
    simp only [findIdx, List.length_cons, List.mem_cons]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte, false_or]
      have ih := findIdx_lt_iff_mem x ys
      constructor
      · intro h; exact ih.mp (by omega)
      · intro h; have := ih.mpr h; omega

theorem getElem?_findIdx_of_lt {α : Type} [DecidableEq α] (x : α) :
    ∀ (seen : List α), findIdx x seen < seen.length → seen[findIdx x seen]? = some x
  | [], h => by simp at h
  | y :: ys, h => by
    simp only [findIdx] at h ⊢
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, ↓reduceIte] at h ⊢
      have hlt : findIdx x ys < ys.length := by simp at h; omega
      rw [Nat.add_comm 1]
      exact getElem?_findIdx_of_lt x ys hlt

theorem findIdx_eq_of_getElem? {α : Type} [DecidableEq α] :
    ∀ (seen : List α) (i : Nat) (x : α),
      seen.Nodup → seen[i]? = some x → findIdx x seen = i
  | [], _, _, _, h => by simp at h
  | y :: ys, 0, x, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp [findIdx, h]
  | y :: ys, i + 1, x, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    have ⟨hy_not_mem, hnd_ys⟩ := List.nodup_cons.mp hnd
    have hmem : x ∈ ys := List.mem_of_getElem? h
    have hne : x ≠ y := fun heq => hy_not_mem (heq ▸ hmem)
    simp only [findIdx, hne, ↓reduceIte]
    rw [findIdx_eq_of_getElem? ys i x hnd_ys h]
    omega

/-- Build the canonical RGS for a list `xs` given the list `seen` of distinct values so far. -/
def buildRGS {α : Type} [DecidableEq α] : List α → List α → List Nat
  | _, [] => []
  | seen, x :: xs =>
    let idx := findIdx x seen
    idx :: buildRGS (if idx = seen.length then seen ++ [x] else seen) xs

theorem buildRGS_length {α : Type} [DecidableEq α] :
    ∀ (seen xs : List α), (buildRGS seen xs).length = xs.length
  | _, [] => rfl
  | seen, x :: xs => by
    simp only [buildRGS, List.length_cons]
    rw [buildRGS_length]

theorem buildRGS_isRGS {α : Type} [DecidableEq α] :
    ∀ (seen xs : List α), IsRGS seen.length (buildRGS seen xs)
  | _, [] => trivial
  | seen, x :: xs => by
    simp only [buildRGS, IsRGS]
    refine ⟨findIdx_le_length x seen, ?_⟩
    by_cases h : findIdx x seen = seen.length
    · simp only [h, ↓reduceIte]
      have hlen : (seen ++ [x]).length = seen.length + 1 := by simp
      rw [← hlen]
      exact buildRGS_isRGS (seen ++ [x]) xs
    · simp only [h, ↓reduceIte]
      exact buildRGS_isRGS seen xs

/-- If two lists produce the same canonical RGS from nodup `seen₁, seen₂` of equal length,
    then their elements have identical equality patterns with each other and with `seen`. -/
theorem buildRGS_same_eq {α : Type} [DecidableEq α] :
    ∀ (seen₁ seen₂ xs₁ xs₂ : List α),
      seen₁.Nodup → seen₂.Nodup → seen₁.length = seen₂.length →
      buildRGS seen₁ xs₁ = buildRGS seen₂ xs₂ →
      xs₁.length = xs₂.length ∧
      (∀ i : Nat, ∀ a₁ a₂, xs₁[i]? = some a₁ → xs₂[i]? = some a₂ →
        (∀ k : Nat, seen₁[k]? = some a₁ ↔ seen₂[k]? = some a₂)) ∧
      (∀ i j : Nat, ∀ a₁ b₁ a₂ b₂,
        xs₁[i]? = some a₁ → xs₁[j]? = some b₁ →
        xs₂[i]? = some a₂ → xs₂[j]? = some b₂ →
        (a₁ = b₁ ↔ a₂ = b₂))
  | _, _, [], [], _, _, _, _ => ⟨rfl, fun _ _ _ h _ => by simp at h, fun _ _ _ _ _ _ h _ _ _ => by simp at h⟩
  | _, _, [], _ :: _, _, _, _, heq => by simp [buildRGS] at heq
  | _, _, _ :: _, [], _, _, _, heq => by simp [buildRGS] at heq
  | seen₁, seen₂, x₁ :: r₁, x₂ :: r₂, hnd₁, hnd₂, hslen, heq => by
    simp only [buildRGS, List.cons.injEq] at heq
    obtain ⟨hidx, hrest⟩ := heq
    have hnew_iff : findIdx x₁ seen₁ = seen₁.length ↔ findIdx x₂ seen₂ = seen₂.length := by
      rw [hidx, hslen]
    let seen₁' := if findIdx x₁ seen₁ = seen₁.length then seen₁ ++ [x₁] else seen₁
    let seen₂' := if findIdx x₂ seen₂ = seen₂.length then seen₂ ++ [x₂] else seen₂
    have hnd₁' : seen₁'.Nodup := by
      dsimp only [seen₁']
      by_cases h : findIdx x₁ seen₁ = seen₁.length
      · simp only [h, ↓reduceIte]
        have hnot : x₁ ∉ seen₁ := fun hm => by
          have := (findIdx_lt_iff_mem x₁ seen₁).mpr hm; omega
        rw [List.nodup_append]
        exact ⟨hnd₁, by simp, fun a ha b hb => by
          simp at hb; subst hb; exact fun heq => hnot (heq ▸ ha)⟩
      · simp only [h, ↓reduceIte]; exact hnd₁
    have hnd₂' : seen₂'.Nodup := by
      dsimp only [seen₂']
      by_cases h : findIdx x₂ seen₂ = seen₂.length
      · simp only [h, ↓reduceIte]
        have hnot : x₂ ∉ seen₂ := fun hm => by
          have := (findIdx_lt_iff_mem x₂ seen₂).mpr hm; omega
        rw [List.nodup_append]
        exact ⟨hnd₂, by simp, fun a ha b hb => by
          simp at hb; subst hb; exact fun heq => hnot (heq ▸ ha)⟩
      · simp only [h, ↓reduceIte]; exact hnd₂
    have hslen' : seen₁'.length = seen₂'.length := by
      dsimp only [seen₁', seen₂']
      by_cases h : findIdx x₁ seen₁ = seen₁.length
      · have h2 := hnew_iff.mp h
        simp only [h, h2, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
        omega
      · have h2 : findIdx x₂ seen₂ ≠ seen₂.length := fun hc => h (hnew_iff.mpr hc)
        simp only [h, h2, ↓reduceIte]
        exact hslen
    have hx_in_seen' : ∀ k : Nat, seen₁'[k]? = some x₁ ↔ seen₂'[k]? = some x₂ := by
      intro k
      dsimp only [seen₁', seen₂']
      by_cases h : findIdx x₁ seen₁ = seen₁.length
      · have h2 := hnew_iff.mp h
        simp only [h, h2, ↓reduceIte]
        have hnot₁ : x₁ ∉ seen₁ := fun hm => by
          have := (findIdx_lt_iff_mem x₁ seen₁).mpr hm; omega
        have hnot₂ : x₂ ∉ seen₂ := fun hm => by
          have := (findIdx_lt_iff_mem x₂ seen₂).mpr hm; omega
        by_cases hk : k < seen₁.length
        · have hk2 : k < seen₂.length := by omega
          rw [List.getElem?_append_left hk, List.getElem?_append_left hk2]
          constructor
          · intro hc; exact absurd (List.mem_of_getElem? hc) hnot₁
          · intro hc; exact absurd (List.mem_of_getElem? hc) hnot₂
        · by_cases hkeq : k = seen₁.length
          · subst hkeq
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            rw [hslen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
            simp
          · have hgt1 : seen₁.length + 1 ≤ k := by omega
            have hgt2 : seen₂.length + 1 ≤ k := by omega
            rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
            simp
      · have h2 : findIdx x₂ seen₂ ≠ seen₂.length := fun hc => h (hnew_iff.mpr hc)
        simp only [h, h2, ↓reduceIte]
        have hlt₁ : findIdx x₁ seen₁ < seen₁.length := by
          have := findIdx_le_length x₁ seen₁; omega
        have hlt₂ : findIdx x₂ seen₂ < seen₂.length := by
          have := findIdx_le_length x₂ seen₂; omega
        constructor
        · intro hk
          have hki := findIdx_eq_of_getElem? seen₁ k x₁ hnd₁ hk
          rw [← hki, hidx]
          exact getElem?_findIdx_of_lt x₂ seen₂ hlt₂
        · intro hk
          have hki := findIdx_eq_of_getElem? seen₂ k x₂ hnd₂ hk
          rw [← hki, ← hidx]
          exact getElem?_findIdx_of_lt x₁ seen₁ hlt₁
    have hx_in_seen : ∀ k : Nat, seen₁[k]? = some x₁ ↔ seen₂[k]? = some x₂ := by
      intro k
      by_cases h : findIdx x₁ seen₁ = seen₁.length
      · have h2 := hnew_iff.mp h
        have hnot₁ : x₁ ∉ seen₁ := fun hm => by
          have := (findIdx_lt_iff_mem x₁ seen₁).mpr hm; omega
        have hnot₂ : x₂ ∉ seen₂ := fun hm => by
          have := (findIdx_lt_iff_mem x₂ seen₂).mpr hm; omega
        constructor
        · intro hc; exact absurd (List.mem_of_getElem? hc) hnot₁
        · intro hc; exact absurd (List.mem_of_getElem? hc) hnot₂
      · have h2 : findIdx x₂ seen₂ ≠ seen₂.length := fun hc => h (hnew_iff.mpr hc)
        have := hx_in_seen' k
        simpa [seen₁', seen₂', h, h2] using this
    obtain ⟨hrlen, hr_seen, hr_eq⟩ := buildRGS_same_eq seen₁' seen₂' r₁ r₂ hnd₁' hnd₂' hslen' hrest
    refine ⟨by simp [hrlen], ?_, ?_⟩
    · intro i a₁ a₂ ha₁ ha₂
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha₁ ha₂
        subst ha₁; subst ha₂
        exact hx_in_seen
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha₁ ha₂
        intro k
        have h' := hr_seen i a₁ a₂ ha₁ ha₂ k
        by_cases hk : k < seen₁.length
        · have hk2 : k < seen₂.length := by omega
          have hs1 : seen₁'[k]? = seen₁[k]? := by
            dsimp only [seen₁']; split
            · exact List.getElem?_append_left hk
            · rfl
          have hs2 : seen₂'[k]? = seen₂[k]? := by
            dsimp only [seen₂']; split
            · exact List.getElem?_append_left hk2
            · rfl
          rw [← hs1, ← hs2]; exact h'
        · have hk2 : ¬ (k < seen₂.length) := by omega
          rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          simp
    · intro i j a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha₁ ha₂
        subst ha₁; subst ha₂
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb₁ hb₂
          subst hb₁; subst hb₂; simp
        | succ j =>
          simp only [List.getElem?_cons_succ] at hb₁ hb₂
          have hseen_b := hr_seen j b₁ b₂ hb₁ hb₂ (findIdx x₁ seen₁)
          have hpos₁ : seen₁'[findIdx x₁ seen₁]? = some x₁ := by
            dsimp only [seen₁']
            by_cases h : findIdx x₁ seen₁ = seen₁.length
            · simp only [h, ↓reduceIte]
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            · simp only [h, ↓reduceIte]
              have hlt : findIdx x₁ seen₁ < seen₁.length := by
                have := findIdx_le_length x₁ seen₁; omega
              exact getElem?_findIdx_of_lt x₁ seen₁ hlt
          have hpos₂ : seen₂'[findIdx x₁ seen₁]? = some x₂ := (hx_in_seen' (findIdx x₁ seen₁)).mp hpos₁
          rw [hpos₁, hpos₂] at hseen_b
          simp only [Option.some.injEq] at hseen_b
          exact hseen_b
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha₁ ha₂
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb₁ hb₂
          subst hb₁; subst hb₂
          have hseen_a := hr_seen i a₁ a₂ ha₁ ha₂ (findIdx x₁ seen₁)
          have hpos₁ : seen₁'[findIdx x₁ seen₁]? = some x₁ := by
            dsimp only [seen₁']
            by_cases h : findIdx x₁ seen₁ = seen₁.length
            · simp only [h, ↓reduceIte]
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            · simp only [h, ↓reduceIte]
              have hlt : findIdx x₁ seen₁ < seen₁.length := by
                have := findIdx_le_length x₁ seen₁; omega
              exact getElem?_findIdx_of_lt x₁ seen₁ hlt
          have hpos₂ : seen₂'[findIdx x₁ seen₁]? = some x₂ := (hx_in_seen' (findIdx x₁ seen₁)).mp hpos₁
          rw [hpos₁, hpos₂] at hseen_a
          simp only [Option.some.injEq] at hseen_a
          constructor
          · intro h; exact (hseen_a.mp h.symm).symm
          · intro h; exact (hseen_a.mpr h.symm).symm
        | succ j =>
          simp only [List.getElem?_cons_succ] at hb₁ hb₂
          exact hr_eq i j a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂

/-- Binary encoding of `k` bits `f 0, ..., f (k - 1)` into `Fin (2 ^ k)`. -/
def encodeBits (f : Nat → Bool) : (k : Nat) → Fin (2 ^ k)
  | 0 => ⟨0, Nat.zero_lt_one⟩
  | k + 1 =>
    let sub := encodeBits f k
    ⟨2 * sub.val + (if f k then 1 else 0), by
      have hs := sub.isLt
      have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp]
      cases f k <;> simp <;> omega⟩

theorem encodeBits_injective (f₁ f₂ : Nat → Bool) :
    ∀ k : Nat, (encodeBits f₁ k).val = (encodeBits f₂ k).val →
      ∀ i < k, f₁ i = f₂ i
  | 0, _, _, hi => nomatch hi
  | k + 1, hval, i, hi => by
    simp only [encodeBits] at hval
    have hfk : f₁ k = f₂ k := by
      cases h1 : f₁ k <;> cases h2 : f₂ k
      · rfl
      · simp [h1, h2] at hval; omega
      · simp [h1, h2] at hval; omega
      · rfl
    have hsub : (encodeBits f₁ k).val = (encodeBits f₂ k).val := by
      rw [hfk] at hval
      cases f₂ k <;> simp at hval <;> omega
    by_cases hik : i = k
    · rw [hik]; exact hfk
    · exact encodeBits_injective f₁ f₂ k hsub i (by omega)

/-- First index `j ∈ {1, ..., n-1}` where `pole (predFin j) = true` (or `1` as fallback). -/
def firstNonZeroOmit {n : Nat} (hn : n ≥ 3) (pole : Fin n → Bool) : Fin n :=
  let rec go (k : Nat) (hk : k ≤ n) : Fin n :=
    if hlt : k < n then
      if pole (predFin ⟨k, hlt⟩) = true then ⟨k, hlt⟩
      else go (k + 1) (by omega)
    else ⟨1, by omega⟩
  go 1 (by omega)

theorem firstNonZeroOmit_pos {n : Nat} (hn : n ≥ 3) (pole : Fin n → Bool) :
    0 < (firstNonZeroOmit hn pole).val := by
  unfold firstNonZeroOmit
  suffices ∀ k (hk : k ≤ n), 1 ≤ k → 0 < (firstNonZeroOmit.go hn pole k hk).val from
    this 1 (by omega) (Nat.le_refl 1)
  intro k hk hk1
  induction hrem : n - k generalizing k with
  | zero =>
    unfold firstNonZeroOmit.go
    have hnot : ¬ (k < n) := by omega
    simp [hnot]
  | succ d ih =>
    unfold firstNonZeroOmit.go
    have hlt : k < n := by omega
    simp only [hlt, ↓reduceDIte]
    split
    · simp; omega
    · exact ih (k + 1) (by omega) (by omega) (by omega)

theorem firstNonZeroOmit_spec {n : Nat} {hn : n ≥ 3} (c : AdmissibleConfig n (by omega)) :
    c.pole (predFin (firstNonZeroOmit hn c.pole)) = true := by
  have hex : ∃ j : Fin n, 0 < j.val ∧ c.pole (predFin j) = true := by
    obtain ⟨p₁, p₂, hp₁, hp₂, hne⟩ := c.two_pole_nests
    by_cases h1 : succFin p₁ = ⟨0, by omega⟩
    · refine ⟨succFin p₂, ?_, ?_⟩
      · have h2 : succFin p₂ ≠ ⟨0, by omega⟩ := fun hc => by
          have := succFin_injective (h1.trans hc.symm)
          rw [this] at hne; exact hne rfl
        have hne0 : (succFin p₂).val ≠ 0 := fun h => h2 (Fin.ext h)
        omega
      · rw [predFin_succFin]; exact hp₂
    · refine ⟨succFin p₁, ?_, ?_⟩
      · have hne0 : (succFin p₁).val ≠ 0 := fun h => h1 (Fin.ext h)
        omega
      · rw [predFin_succFin]; exact hp₁
  obtain ⟨j, hjpos, hjpole⟩ := hex
  unfold firstNonZeroOmit
  suffices ∀ k (hk : k ≤ n), k ≤ j.val →
      c.pole (predFin (firstNonZeroOmit.go hn c.pole k hk)) = true from
    this 1 (by omega) hjpos
  intro k hk hkj
  induction hrem : n - k generalizing k with
  | zero => omega
  | succ d ih =>
    unfold firstNonZeroOmit.go
    have hlt : k < n := by omega
    simp only [hlt, ↓reduceDIte]
    split
    · assumption
    · rename_i hnot
      have hne : k ≠ j.val := by
        intro heq
        have hfin : (⟨k, hlt⟩ : Fin n) = j := Fin.ext heq
        rw [hfin] at hnot
        exact hnot hjpole
      exact ih (k + 1) (by omega) (by omega) (by omega)

/-- Delete index `o'` (with `o'.val > 0`) from `Fin n`, mapping `Fin (n - 1) → Fin n`. -/
def skipIdx {n : Nat} (o' : Fin n) (j : Fin (n - 1)) : Fin n :=
  if h : j.val < o'.val then ⟨j.val, by omega⟩ else ⟨j.val + 1, by omega⟩

theorem skipIdx_zero {n : Nat} (hn : n ≥ 3) (o' : Fin n) (ho : 0 < o'.val) :
    skipIdx o' ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [skipIdx, ho]

theorem skipIdx_surj {n : Nat} (o' : Fin n) (x : Fin n) (hne : x ≠ o') :
    ∃ j : Fin (n - 1), skipIdx o' j = x := by
  by_cases hlt : x.val < o'.val
  · refine ⟨⟨x.val, by omega⟩, ?_⟩
    apply Fin.ext; simp [skipIdx, hlt]
  · have hgt : o'.val < x.val := by
      have : x.val ≠ o'.val := fun h => hne (Fin.ext h)
      omega
    refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
    apply Fin.ext
    have hnot : ¬ (x.val - 1 < o'.val) := by omega
    simp [skipIdx, hnot]
    omega

/-- Helper: parity of countP on `List.finRange n` determines `pole (n - 2)` from `pole 1 .. pole (n - 3)`. -/
theorem countP_finRange_eq_of_eq_except {n : Nat} (p₁ p₂ : Fin n → Bool) (k : Fin n)
    (heq : ∀ i : Fin n, i ≠ k → p₁ i = p₂ i)
    (hpar : (List.finRange n).countP p₁ % 2 = (List.finRange n).countP p₂ % 2) :
    p₁ k = p₂ k := by
  suffices ∀ (l : List (Fin n)), l.Nodup → k ∈ l →
      (∀ i ∈ l, i ≠ k → p₁ i = p₂ i) →
      l.countP p₁ % 2 = l.countP p₂ % 2 → p₁ k = p₂ k by
    exact this (List.finRange n) (List.nodup_finRange n) (List.mem_finRange k)
      (fun i _ hi => heq i hi) hpar
  intro l hnd hmem hall hmod
  induction l with
  | nil => cases hmem
  | cons a t ih =>
    have ⟨ha_not, hnd_t⟩ := List.nodup_cons.mp hnd
    simp only [List.countP_cons] at hmod
    by_cases hak : a = k
    · subst hak
      have ht_eq : t.countP p₁ = t.countP p₂ := by
        apply List.countP_congr
        intro x hx
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        rw [hall x (List.mem_cons_of_mem _ hx) hne]
      rw [ht_eq] at hmod
      cases h1 : p₁ a <;> cases h2 : p₂ a <;> simp [h1, h2] at hmod
      · rfl
      · omega
      · omega
      · rfl
    · have ha_eq : p₁ a = p₂ a := hall a (List.mem_cons_self ..) hak
      rw [ha_eq] at hmod
      have hmem_t : k ∈ t := by
        cases hmem with
        | head => exact absurd rfl hak
        | tail _ ht => exact ht
      have hmod_t : t.countP p₁ % 2 = t.countP p₂ % 2 := by
        cases hp2 : p₂ a <;> rw [hp2] at hmod <;> simp at hmod <;> omega
      exact ih hnd_t hmem_t (fun i hi hne => hall i (List.mem_cons_of_mem _ hi) hne) hmod_t

/-- Theorem 2 (Explicit Upper Bound via Complete Rigidity):
    For every period n ≥ 3, the number of admissible n-cycle configurations of Herman rings
    in M_o is at most `2^(n - 3) * bell (n - 1)`. -/
theorem upper_bound (n : Nat) (hn : n ≥ 3) :
    CardLe (AdmissibleConfig n (by omega)) (2 ^ (n - 3) * bell (n - 1)) := by
  let encodePole (c : AdmissibleConfig n (by omega)) : Fin (2 ^ (n - 3)) :=
    encodeBits (fun i => if h : i + 1 < n then c.pole ⟨i + 1, h⟩ else false) (n - 3)
  let rootList (c : AdmissibleConfig n (by omega)) : List (Fin n) :=
    let o' := firstNonZeroOmit hn c.pole
    (List.finRange (n - 1)).map (fun j => c.root (skipIdx o' j))
  let encodeNest (c : AdmissibleConfig n (by omega)) : Fin (bell (n - 1)) :=
    let rl := rootList c
    let rgs := buildRGS [] rl
    have hlen : rgs.length = n - 1 := by
      simp [rgs, rl, rootList, buildRGS_length]
    let e := encodeRGS 0 rgs (buildRGS_isRGS [] rl)
    ⟨e.val, by rw [← hlen]; exact e.isLt⟩
  refine ⟨fun c =>
    let p := encodePole c
    let q := encodeNest c
    ⟨p.val * bell (n - 1) + q.val, by
      have hp := p.isLt
      have hq := q.isLt
      have h1 : (p.val + 1) * bell (n - 1) ≤ 2 ^ (n - 3) * bell (n - 1) :=
        Nat.mul_le_mul_right _ hp
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega⟩, ?_⟩
  intro c₁ c₂ hpair
  have hval : (encodePole c₁).val * bell (n - 1) + (encodeNest c₁).val =
      (encodePole c₂).val * bell (n - 1) + (encodeNest c₂).val :=
    congrArg Fin.val hpair
  have hq₁ := (encodeNest c₁).isLt
  have hq₂ := (encodeNest c₂).isLt
  have ⟨hp_eq, hq_eq⟩ := mul_add_eq_imp hq₁ hq₂ hval
  -- Step 1: deduce c₁.pole = c₂.pole
  have hbits := encodeBits_injective _ _ (n - 3) hp_eq
  have hpole_except : ∀ i : Fin n, i ≠ ⟨n - 2, by omega⟩ → c₁.pole i = c₂.pole i := by
    intro i hne
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
      rw [hi0, zero_not_pole c₁, zero_not_pole c₂]
    · by_cases hlast : i.val = n - 1
      · have hil : i = predFin ⟨0, by omega⟩ := by
          apply Fin.ext
          change i.val = (0 + n - 1) % n
          rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          exact hlast
        rw [hil, c₁.zero_omit, c₂.zero_omit]
      · have hne2 : i.val ≠ n - 2 := fun h => hne (Fin.ext h)
        have hlt : i.val - 1 < n - 3 := by omega
        have hb := hbits (i.val - 1) hlt
        have hlt_n : i.val - 1 + 1 < n := by omega
        simp only [hlt_n, ↓reduceDIte] at hb
        have hfin : (⟨i.val - 1 + 1, hlt_n⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        rw [hfin] at hb
        exact hb
  have hpole_n2 : c₁.pole ⟨n - 2, by omega⟩ = c₂.pole ⟨n - 2, by omega⟩ :=
    countP_finRange_eq_of_eq_except c₁.pole c₂.pole ⟨n - 2, by omega⟩ hpole_except
      (by rw [c₁.pole_even, c₂.pole_even])
  have hpole : c₁.pole = c₂.pole := by
    funext i
    by_cases h : i = ⟨n - 2, by omega⟩
    · rw [h]; exact hpole_n2
    · exact hpole_except i h
  -- Step 2: deduce same nest partition on Fin n
  have hrgs_eq : buildRGS [] (rootList c₁) = buildRGS [] (rootList c₂) := by
    apply encodeRGS_injective 0 _ _ (buildRGS_isRGS [] (rootList c₁)) (buildRGS_isRGS [] (rootList c₂))
    · simp [rootList, buildRGS_length]
    · exact hq_eq
  have hsame_list := (buildRGS_same_eq [] [] (rootList c₁) (rootList c₂)
    List.nodup_nil List.nodup_nil rfl hrgs_eq).2.2
  let o' := firstNonZeroOmit hn c₁.pole
  have ho'_eq : firstNonZeroOmit hn c₂.pole = o' := by rw [← hpole]
  have ho'_pos : 0 < o'.val := firstNonZeroOmit_pos hn c₁.pole
  have ho'_ne0 : o' ≠ ⟨0, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hr1_o' : c₁.root o' = c₁.root ⟨0, by omega⟩ :=
    (c₁.same_root_of_lt ((c₁.omit_anc_iff o' ho'_ne0).mpr (firstNonZeroOmit_spec c₁))).symm
  have hr2_o' : c₂.root o' = c₂.root ⟨0, by omega⟩ := by
    have hsp := @firstNonZeroOmit_spec n hn c₂
    rw [ho'_eq] at hsp
    exact (c₂.same_root_of_lt ((c₂.omit_anc_iff o' ho'_ne0).mpr hsp)).symm
  have hsame_skip : ∀ j₁ j₂ : Fin (n - 1),
      c₁.root (skipIdx o' j₁) = c₁.root (skipIdx o' j₂) ↔
      c₂.root (skipIdx o' j₁) = c₂.root (skipIdx o' j₂) := by
    intro j₁ j₂
    have h1a : (rootList c₁)[j₁.val]? = some (c₁.root (skipIdx o' j₁)) := by
      rw [List.getElem?_eq_getElem (by simp [rootList])]
      simp [rootList, o']
    have h1b : (rootList c₁)[j₂.val]? = some (c₁.root (skipIdx o' j₂)) := by
      rw [List.getElem?_eq_getElem (by simp [rootList])]
      simp [rootList, o']
    have h2a : (rootList c₂)[j₁.val]? = some (c₂.root (skipIdx o' j₁)) := by
      rw [List.getElem?_eq_getElem (by simp [rootList])]
      simp [rootList, ho'_eq]
    have h2b : (rootList c₂)[j₂.val]? = some (c₂.root (skipIdx o' j₂)) := by
      rw [List.getElem?_eq_getElem (by simp [rootList])]
      simp [rootList, ho'_eq]
    exact hsame_list j₁.val j₂.val _ _ _ _ h1a h1b h2a h2b
  have hnest : ∀ a b : Fin n, c₁.root a = c₁.root b ↔ c₂.root a = c₂.root b := by
    intro a b
    -- Map any x to a j : Fin (n - 1) with c_i.root x = c_i.root (skipIdx o' j)
    have hrep : ∀ x : Fin n, ∃ j : Fin (n - 1),
        c₁.root x = c₁.root (skipIdx o' j) ∧ c₂.root x = c₂.root (skipIdx o' j) := by
      intro x
      by_cases hx : x = o'
      · subst hx
        refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · rw [skipIdx_zero hn o' ho'_pos]; exact hr1_o'
        · rw [skipIdx_zero hn o' ho'_pos]; exact hr2_o'
      · obtain ⟨j, hj⟩ := skipIdx_surj o' x hx
        exact ⟨j, by rw [hj], by rw [hj]⟩
    obtain ⟨ja, ha1, ha2⟩ := hrep a
    obtain ⟨jb, hb1, hb2⟩ := hrep b
    rw [ha1, hb1, ha2, hb2]
    exact hsame_skip ja jb
  exact rigidity c₁ c₂ hpole hnest

/-! ## Section 4: Explicit Super-Exponential Lower Bound Family (Theorem 3) -/

/-- Sum of lengths of arcs `1, 2, ..., r - 1` where arc `s` has length `2*t - s`. -/
def arcOffset (t : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | r + 2 => arcOffset t (r + 1) + (2 * t - (r + 1))

theorem arcOffset_step (t r : Nat) (hr : 1 ≤ r) :
    arcOffset t (r + 1) = arcOffset t r + (2 * t - r) := by
  cases r with
  | zero => omega
  | succ k => rfl

theorem arcOffset_mono (t : Nat) : ∀ r₁ r₂, r₁ ≤ r₂ → arcOffset t r₁ ≤ arcOffset t r₂ := by
  intro r₁ r₂ hle
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m h ih =>
    cases m with
    | zero => exact ih
    | succ k =>
      simp only [arcOffset]
      omega

theorem n_ge_three_of_lb {t n : Nat} (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) : n ≥ 3 := by
  have h1 : 1 * 3 ≤ t * (2 * t + 1) := Nat.mul_le_mul ht (by omega)
  omega

theorem arcOffset_full (t : Nat) : ∀ m ≤ 2 * t,
    2 * arcOffset t (m + 1) = m * (4 * t - m - 1) := by
  intro m hm
  induction m with
  | zero => simp [arcOffset]
  | succ k ih =>
    have hk : k ≤ 2 * t := by omega
    have ihk := ih hk
    rw [arcOffset_step t (k + 1) (by omega)]
    have hmul : 2 * (arcOffset t (k + 1) + (2 * t - (k + 1))) =
        2 * arcOffset t (k + 1) + 2 * (2 * t - (k + 1)) := Nat.mul_add ..
    rw [hmul, ihk]
    -- Show k * (4*t - k - 1) + 2 * (2*t - k - 1) = (k + 1) * (4*t - k - 2)
    have h1 : 4 * t - (k + 1) - 1 = 4 * t - k - 2 := by omega
    rw [h1]
    have h2 : 4 * t - k - 1 = (4 * t - k - 2) + 1 := by omega
    rw [h2, Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

theorem arcOffset_end (t : Nat) (ht : t ≥ 1) :
    arcOffset t (2 * t) = t * (2 * t - 1) := by
  have h := arcOffset_full t (2 * t - 1) (by omega)
  have h1 : 2 * t - 1 + 1 = 2 * t := by omega
  have h2 : 4 * t - (2 * t - 1) - 1 = 2 * t := by omega
  rw [h1, h2] at h
  have h3 : (2 * t - 1) * (2 * t) = 2 * (t * (2 * t - 1)) := by
    rw [Nat.mul_comm (2 * t - 1) (2 * t), Nat.mul_assoc]
  rw [h3] at h
  omega

/-- Start position of arc `r` (`0 ≤ r < 2*t`) in `Fin n` where `L1 = n - t * (2*t - 1)`. -/
def arcStart (t n : Nat) (r : Nat) : Nat :=
  if r = 0 then 0 else (n - t * (2 * t - 1)) + arcOffset t r

/-- Pole position of arc `r` (`0 ≤ r < 2*t`). -/
def polePos (t n : Nat) (r : Nat) : Nat :=
  if r = 0 then (n - t * (2 * t - 1)) - 1
  else arcStart t n r + (2 * t - r - 1)

theorem polePos_lt_n (t n r : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) (hr : r < 2 * t) :
    polePos t n r < n := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  unfold polePos
  by_cases hr0 : r = 0
  · simp only [hr0, ↓reduceIte]; omega
  · simp only [hr0, ↓reduceIte, arcStart]
    have hstep : arcOffset t r + (2 * t - r) = arcOffset t (r + 1) :=
      (arcOffset_step t r (by omega)).symm
    have hle : arcOffset t (r + 1) ≤ arcOffset t (2 * t) := arcOffset_mono t (r + 1) (2 * t) (by omega)
    rw [arcOffset_end t ht] at hle
    omega

theorem polePos_last (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) :
    polePos t n (2 * t - 1) = n - 1 := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  unfold polePos arcStart
  have hne : 2 * t - 1 ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hstep : arcOffset t (2 * t - 1) + 1 = arcOffset t (2 * t) := by
    have := arcOffset_step t (2 * t - 1) (by omega)
    have h1 : 2 * t - 1 + 1 = 2 * t := by omega
    have h2 : 2 * t - (2 * t - 1) = 1 := by omega
    rw [h1, h2] at this
    exact this.symm
  rw [arcOffset_end t ht] at hstep
  omega

theorem polePos_succ_eq_arcStart (t n r : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    (hr : r + 1 < 2 * t) :
    polePos t n r + 1 = arcStart t n (r + 1) := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  unfold polePos arcStart
  by_cases hr0 : r = 0
  · subst hr0
    simp only [↓reduceIte, Nat.zero_add]
    have : (1 : Nat) ≠ 0 := by omega
    simp only [this, ↓reduceIte, arcOffset, Nat.add_zero]
    omega
  · have hne1 : r + 1 ≠ 0 := by omega
    simp only [hr0, hne1, ↓reduceIte]
    rw [arcOffset_step t r (by omega)]
    omega

theorem polePos_strictMono (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) :
    ∀ r₁ r₂, r₁ < r₂ → r₂ < 2 * t → polePos t n r₁ < polePos t n r₂ := by
  intro r₁ r₂ hlt hr₂
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  by_cases h1 : r₁ = 0
  · subst h1
    have hne : r₂ ≠ 0 := by omega
    simp only [polePos, arcStart, ↓reduceIte, hne]
    omega
  · have hne2 : r₂ ≠ 0 := by omega
    simp only [polePos, arcStart, h1, hne2, ↓reduceIte]
    have hstep := arcOffset_step t r₁ (by omega)
    have hmono := arcOffset_mono t (r₁ + 1) r₂ (by omega)
    omega

theorem polePos_injective (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    {r₁ r₂ : Nat} (h1 : r₁ < 2 * t) (h2 : r₂ < 2 * t)
    (heq : polePos t n r₁ = polePos t n r₂) : r₁ = r₂ := by
  match Nat.lt_trichotomy r₁ r₂ with
  | Or.inl hlt => exact absurd heq (Nat.ne_of_lt (polePos_strictMono t n ht hn r₁ r₂ hlt h2))
  | Or.inr (Or.inl h) => exact h
  | Or.inr (Or.inr hgt) => exact absurd heq.symm (Nat.ne_of_lt (polePos_strictMono t n ht hn r₂ r₁ hgt h1))

/-- Classification of each ring `x ∈ {0, ..., n-1}` in the lower-bound construction. -/
inductive Region where
  | chain (r k : Nat)
  | pole0
  | lastFree
  | free (idx : Nat)
  deriving DecidableEq

/-- Find the arc `r ∈ [1, 2*t - 1]` containing `x ≥ L1`. -/
def findArc (t n : Nat) (x : Nat) : Nat → Region
  | 0 => Region.pole0
  | r + 1 =>
    if r + 1 < 2 * t then
      let s := arcStart t n (r + 1)
      if s ≤ x then Region.chain (r + 1) (x - s)
      else findArc t n x r
    else findArc t n x r

def classify (t n : Nat) (x : Nat) : Region :=
  let L1 := n - t * (2 * t - 1)
  if x < 2 * t - 1 then Region.chain 0 x
  else if x = L1 - 1 then Region.pole0
  else if x = L1 - 2 then Region.lastFree
  else if x < L1 - 2 then Region.free (x - (2 * t - 1))
  else findArc t n x (2 * t - 1)

theorem findArc_spec (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    (x : Nat) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r < 2 * t)
    (hlo : arcStart t n r ≤ x) (hhi : x ≤ polePos t n r) :
    ∀ m, r ≤ m → m < 2 * t → findArc t n x m = Region.chain r (x - arcStart t n r) := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  intro m hrm hm
  induction m with
  | zero => omega
  | succ j ih =>
    unfold findArc
    simp only [hm, ↓reduceIte]
    by_cases heq : r = j + 1
    · subst heq
      simp only [hlo, ↓reduceIte]
    · have hlt : r < j + 1 := by omega
      have hnot : ¬ (arcStart t n (j + 1) ≤ x) := by
        have hsucc := polePos_succ_eq_arcStart t n r ht hn (by omega)
        have hmono : arcStart t n (r + 1) ≤ arcStart t n (j + 1) := by
          simp only [arcStart, show r + 1 ≠ 0 by omega, show j + 1 ≠ 0 by omega, ↓reduceIte]
          have := arcOffset_mono t (r + 1) (j + 1) (by omega); omega
        omega
      simp only [hnot, ↓reduceIte]
      exact ih (by omega) (by omega)

theorem classify_chain_pos (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    (r k : Nat) (hr1 : 1 ≤ r) (hr2 : r < 2 * t) (hk : r + k < 2 * t) :
    classify t n (arcStart t n r + k) = Region.chain r k := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  have hx_ge : n - t * (2 * t - 1) ≤ arcStart t n r + k := by
    simp only [arcStart, show r ≠ 0 by omega, ↓reduceIte]; omega
  unfold classify
  have h1 : ¬ (arcStart t n r + k < 2 * t - 1) := by omega
  have h2 : ¬ (arcStart t n r + k = n - t * (2 * t - 1) - 1) := by omega
  have h3 : ¬ (arcStart t n r + k = n - t * (2 * t - 1) - 2) := by omega
  have h4 : ¬ (arcStart t n r + k < n - t * (2 * t - 1) - 2) := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  have hhi : arcStart t n r + k ≤ polePos t n r := by
    simp only [polePos, show r ≠ 0 by omega, ↓reduceIte]; omega
  have hf := findArc_spec t n ht hn (arcStart t n r + k) r hr1 hr2 (by omega) hhi (2 * t - 1)
    (by omega) (by omega)
  rw [hf]
  have hsub : arcStart t n r + k - arcStart t n r = k := Nat.add_sub_cancel_left ..
  rw [hsub]

theorem classify_polePos_pos (t n r : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    (hr1 : 1 ≤ r) (hr2 : r < 2 * t) :
    classify t n (polePos t n r) = Region.chain r (2 * t - 1 - r) := by
  have h : polePos t n r = arcStart t n r + (2 * t - 1 - r) := by
    simp only [polePos, show r ≠ 0 by omega, ↓reduceIte]; omega
  rw [h]
  exact classify_chain_pos t n ht hn r (2 * t - 1 - r) hr1 hr2 (by omega)

theorem classify_polePos_zero (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) :
    classify t n (polePos t n 0) = Region.pole0 := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  unfold polePos classify
  simp only [↓reduceIte]
  have h1 : ¬ (n - t * (2 * t - 1) - 1 < 2 * t - 1) := by omega
  simp only [h1, ↓reduceIte]

theorem findArc_sound (t n : Nat) (_ht : t ≥ 1) (_hn : n ≥ t * (2 * t + 1))
    (x : Nat) (hlo : n - t * (2 * t - 1) ≤ x) (_hhi : x < n) :
    ∀ m, m < 2 * t → 1 ≤ m → x < arcStart t n m + (2 * t - m) →
      ∃ r k, 1 ≤ r ∧ r ≤ m ∧ r + k < 2 * t ∧
        x = arcStart t n r + k ∧ findArc t n x m = Region.chain r k := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  intro m hm hm1 hxlt
  induction m with
  | zero => omega
  | succ j ih =>
    unfold findArc
    simp only [hm, ↓reduceIte]
    by_cases hge : arcStart t n (j + 1) ≤ x
    · simp only [hge, ↓reduceIte]
      exact ⟨j + 1, x - arcStart t n (j + 1), by omega, Nat.le_refl _, by omega, by omega, rfl⟩
    · simp only [hge, ↓reduceIte]
      have hj1 : 1 ≤ j := by
        cases j with
        | zero =>
          exfalso; apply hge
          simp only [arcStart, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, arcOffset, Nat.add_zero]
          exact hlo
        | succ _ => omega
      have hxlt' : x < arcStart t n j + (2 * t - j) := by
        have hstep := arcOffset_step t j hj1
        simp only [arcStart, show j + 1 ≠ 0 by omega, show j ≠ 0 by omega, ↓reduceIte] at hge ⊢
        omega
      obtain ⟨r, k, hr1, hrj, hrk, hxeq, hfa⟩ := ih (by omega) hj1 hxlt'
      exact ⟨r, k, hr1, by omega, hrk, hxeq, hfa⟩

/-- Soundness of `classify`: every `x < n` falls into a well-formed region with exact inverse formula. -/
theorem classify_sound (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) (x : Nat) (hx : x < n) :
    match classify t n x with
    | Region.chain r k =>
      r < 2 * t ∧ r + k < 2 * t ∧ k < 2 * t - 1 ∧ x = arcStart t n r + k
    | Region.pole0 =>
      x = n - t * (2 * t - 1) - 1
    | Region.lastFree =>
      n - t * (2 * t - 1) > 2 * t ∧ x = n - t * (2 * t - 1) - 2
    | Region.free idx =>
      idx < n - t * (2 * t + 1) - 1 ∧ x = (2 * t - 1) + idx := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  unfold classify
  by_cases h1 : x < 2 * t - 1
  · simp only [h1, ↓reduceIte, arcStart]
    exact ⟨by omega, by omega, trivial, by omega⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x = n - t * (2 * t - 1) - 1
    · simp only [h2, ↓reduceIte]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : x = n - t * (2 * t - 1) - 2
      · simp only [h3, ↓reduceIte]
        exact ⟨by omega, trivial⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : x < n - t * (2 * t - 1) - 2
        · simp only [h4, ↓reduceIte]
          exact ⟨by omega, by omega⟩
        · simp only [h4, ↓reduceIte]
          have hxge : n - t * (2 * t - 1) ≤ x := by omega
          have hxlt_last : x < arcStart t n (2 * t - 1) + (2 * t - (2 * t - 1)) := by
            have hp := polePos_last t n ht hn
            simp only [polePos, show 2 * t - 1 ≠ 0 by omega, ↓reduceIte] at hp
            omega
          obtain ⟨r, k, hr1, hrm, hrk, hxeq, hfa⟩ :=
            findArc_sound t n ht hn x hxge hx (2 * t - 1) (by omega) (by omega) hxlt_last
          rw [hfa]
          exact ⟨by omega, hrk, by omega, hxeq⟩

/-- Define the lower-bound configuration `mkConfig` given `choice : Fin M → Fin t`
    where `M = n - t * (2 * t + 1) - 1`. -/
def mkRootVal (t n : Nat) (choice : Fin (n - t * (2 * t + 1) - 1) → Fin t) (x : Nat) : Nat :=
  match classify t n x with
  | Region.chain _ k => polePos t n (2 * t - 1 - k)
  | Region.pole0 => polePos t n 0
  | Region.lastFree => n - t * (2 * t - 1) - 2
  | Region.free idx =>
    if h : idx < n - t * (2 * t + 1) - 1 then
      polePos t n (2 * (choice ⟨idx, h⟩).val)
    else x

def mkPole (t n : Nat) (x : Nat) : Bool :=
  match classify t n x with
  | Region.chain r k => decide (r + k = 2 * t - 1)
  | Region.pole0 => true
  | Region.lastFree => false
  | Region.free _ => false

def mkLt (t n : Nat) (choice : Fin (n - t * (2 * t + 1) - 1) → Fin t) (x y : Nat) : Bool :=
  match classify t n x, classify t n y with
  | Region.chain rx kx, Region.chain ry ky => decide (kx = ky ∧ rx < ry)
  | Region.free idx, _ =>
    if h : idx < n - t * (2 * t + 1) - 1 then
      decide (y = polePos t n (2 * (choice ⟨idx, h⟩).val))
    else false
  | _, _ => false

theorem mkPole_iff (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) (x : Nat) (hx : x < n) :
    mkPole t n x = true ↔ ∃ r, r < 2 * t ∧ x = polePos t n r := by
  have hs := classify_sound t n ht hn x hx
  unfold mkPole
  cases hcl : classify t n x with
  | chain r k =>
    rw [hcl] at hs
    obtain ⟨hr, hrk, hk, hxeq⟩ := hs
    simp only [decide_eq_true_eq]
    constructor
    · intro hsum
      refine ⟨r, hr, ?_⟩
      have hr0 : r ≠ 0 := by omega
      simp only [polePos, hr0, ↓reduceIte]
      omega
    · rintro ⟨r', hr', hpeq⟩
      by_cases hr'0 : r' = 0
      · subst hr'0
        rw [hpeq, classify_polePos_zero t n ht hn] at hcl
        cases hcl
      · rw [hpeq, classify_polePos_pos t n r' ht hn (by omega) hr'] at hcl
        injection hcl with hreq hkeq
        omega
  | pole0 =>
    rw [hcl] at hs
    simp only [true_iff]
    exact ⟨0, by omega, by simp [polePos, hs]⟩
  | lastFree =>
    rw [hcl] at hs
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨r', hr', hpeq⟩
    by_cases hr'0 : r' = 0
    · subst hr'0
      rw [hpeq, classify_polePos_zero t n ht hn] at hcl; cases hcl
    · rw [hpeq, classify_polePos_pos t n r' ht hn (by omega) hr'] at hcl; cases hcl
  | free idx =>
    rw [hcl] at hs
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨r', hr', hpeq⟩
    by_cases hr'0 : r' = 0
    · subst hr'0
      rw [hpeq, classify_polePos_zero t n ht hn] at hcl; cases hcl
    · rw [hpeq, classify_polePos_pos t n r' ht hn (by omega) hr'] at hcl; cases hcl

theorem nodup_map_of_inj {α β : Type} (f : α → β) (hinj : ∀ a b, f a = f b → a = b) :
    ∀ l : List α, l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | a :: t, hnd => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, nodup_map_of_inj f hinj t ht⟩
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    exact ha (hinj b a hfb ▸ hb)

theorem mkPole_count (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) :
    (List.finRange n).countP (fun i => mkPole t n i.val) = 2 * t := by
  let poleFins : List (Fin n) :=
    (List.finRange (2 * t)).map (fun r => ⟨polePos t n r.val, polePos_lt_n t n r.val ht hn r.isLt⟩)
  have hnd : poleFins.Nodup :=
    nodup_map_of_inj _ (fun a b hab => Fin.ext (polePos_injective t n ht hn a.isLt b.isLt (congrArg Fin.val hab)))
      (List.finRange (2 * t)) (List.nodup_finRange (2 * t))
  have hiff : ∀ i : Fin n, mkPole t n i.val = true ↔ i ∈ poleFins := by
    intro i
    rw [mkPole_iff t n ht hn i.val i.isLt]
    simp only [poleFins, List.mem_map, List.mem_finRange, true_and]
    constructor
    · rintro ⟨r, hr, hreq⟩
      exact ⟨⟨r, hr⟩, Fin.ext hreq.symm⟩
    · rintro ⟨r, hreq⟩
      exact ⟨r.val, r.isLt, (congrArg Fin.val hreq).symm⟩
  have hcount : ∀ (l s : List (Fin n)), l.Nodup → s.Nodup → (∀ x ∈ s, x ∈ l) →
      l.countP (fun x => decide (x ∈ s)) = s.length := by
    intro l s hl hs hsub
    induction s generalizing l with
    | nil =>
      simp only [List.not_mem_nil, decide_false, List.length_nil]
      clear hl hs hsub
      induction l with
      | nil => rfl
      | cons a t ih => simp [ih]
    | cons a s' ih =>
      have ⟨ha_not, hs'⟩ := List.nodup_cons.mp hs
      have ha_in : a ∈ l := hsub a (List.mem_cons_self ..)
      have hsplit : ∀ (u : List (Fin n)),
          u.countP (fun x => decide (x ∈ a :: s')) =
          u.countP (fun x => decide (x = a)) + u.countP (fun x => decide (x ∈ s')) := by
        intro u
        induction u with
        | nil => rfl
        | cons b u' ihu =>
          simp only [List.countP_cons]
          rw [ihu]
          by_cases hba : b = a
          · subst hba
            have h1 : decide (b ∈ b :: s') = true := by simp
            have h2 : decide (b = b) = true := by simp
            have h3 : decide (b ∈ s') = false := by simp [ha_not]
            rw [h1, h2, h3]; simp; omega
          · by_cases hbs : b ∈ s'
            · have h1 : decide (b ∈ a :: s') = true := by simp [hbs]
              have h2 : decide (b = a) = false := by simp [hba]
              have h3 : decide (b ∈ s') = true := by simp [hbs]
              rw [h1, h2, h3]; simp; omega
            · have h1 : decide (b ∈ a :: s') = false := by simp [hba, hbs]
              have h2 : decide (b = a) = false := by simp [hba]
              have h3 : decide (b ∈ s') = false := by simp [hbs]
              rw [h1, h2, h3]; simp
      rw [hsplit l, ih l hl hs' (fun x hx => hsub x (List.mem_cons_of_mem _ hx))]
      have hzero_of_not_mem : ∀ (u : List (Fin n)), a ∉ u → u.countP (fun x => decide (x = a)) = 0 := by
        intro u hnot
        induction u with
        | nil => rfl
        | cons c v ihv =>
          simp only [List.countP_cons]
          have hca : c ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
          have hnotv : a ∉ v := fun h => hnot (List.mem_cons_of_mem _ h)
          simp [hca, ihv hnotv]
      have hone : l.countP (fun x => decide (x = a)) = 1 := by
        clear hs hsub ih hsplit s' ha_not hs'
        induction l with
        | nil => cases ha_in
        | cons b u' ihu =>
          have ⟨hb_not, hu'⟩ := List.nodup_cons.mp hl
          simp only [List.countP_cons]
          by_cases hba : b = a
          · subst hba
            rw [hzero_of_not_mem u' hb_not]; simp
          · have ha_u' : a ∈ u' := by
              cases ha_in with
              | head => exact absurd rfl hba
              | tail _ ht' => exact ht'
            simp [hba, ihu hu' ha_u']
      simp [hone]; omega
  have hcongr : (List.finRange n).countP (fun i => mkPole t n i.val) =
      (List.finRange n).countP (fun i => decide (i ∈ poleFins)) := by
    apply List.countP_congr
    intro x _
    rw [hiff x, decide_eq_true_eq]
  rw [hcongr, hcount (List.finRange n) poleFins (List.nodup_finRange n) hnd
    (fun x _ => List.mem_finRange x)]
  simp [poleFins]

/-- Explicit successor classification for `mkConfig`. -/
theorem classify_succ_chain_nonpole (t n r k : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    (hr : r < 2 * t) (hrk : r + k + 1 < 2 * t) (hnot_end0 : ¬ (r = 0 ∧ k = 2 * t - 2)) :
    classify t n (((arcStart t n r + k) + 1) % n) = Region.chain r (k + 1) := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  by_cases hr0 : r = 0
  · subst hr0
    have hk : k + 1 < 2 * t - 1 := by omega
    have hlt_n : k + 1 < n := by omega
    simp only [arcStart, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hlt_n]
    unfold classify
    simp only [hk, ↓reduceIte]
  · have hlt_n : arcStart t n r + (k + 1) < n := by
      have hp := polePos_lt_n t n r ht hn hr
      simp only [polePos, hr0, ↓reduceIte] at hp
      omega
    have heq : (arcStart t n r + k + 1) % n = arcStart t n r + (k + 1) := by
      rw [Nat.add_assoc, Nat.mod_eq_of_lt hlt_n]
    rw [heq]
    exact classify_chain_pos t n ht hn r (k + 1) (by omega) hr (by omega)

theorem classify_succ_pole (t n r : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) (hr : r < 2 * t) :
    classify t n ((polePos t n r + 1) % n) =
      if r + 1 < 2 * t then Region.chain (r + 1) 0 else Region.chain 0 0 := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  by_cases hlt : r + 1 < 2 * t
  · simp only [hlt, ↓reduceIte]
    rw [polePos_succ_eq_arcStart t n r ht hn hlt]
    have hlt_n : arcStart t n (r + 1) < n := by
      have hp := polePos_lt_n t n (r + 1) ht hn hlt
      simp only [polePos, show r + 1 ≠ 0 by omega, ↓reduceIte] at hp
      omega
    rw [Nat.mod_eq_of_lt hlt_n]
    have h := classify_chain_pos t n ht hn (r + 1) 0 (by omega) hlt (by omega)
    simpa using h
  · simp only [hlt, ↓reduceIte]
    have hreq : r = 2 * t - 1 := by omega
    subst hreq
    rw [polePos_last t n ht hn]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self]
    unfold classify
    have h0 : 0 < 2 * t - 1 := by omega
    simp only [h0, ↓reduceIte]

theorem classify_lastFree_eq (t n : Nat) (ht : t ≥ 1) (hn : n > t * (2 * t + 1)) :
    classify t n (n - t * (2 * t - 1) - 2) = Region.lastFree := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  unfold classify
  have h1 : ¬ (n - t * (2 * t - 1) - 2 < 2 * t - 1) := by omega
  have h2 : ¬ (n - t * (2 * t - 1) - 2 = n - t * (2 * t - 1) - 1) := by omega
  simp only [h1, h2, ↓reduceIte]

/-- Construct the admissible configuration `mkConfig t n choice` for any `t ≥ 1`, `n ≥ t * (2*t + 1)`. -/
def mkConfig (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    (choice : Fin (n - t * (2 * t + 1) - 1) → Fin t) :
    AdmissibleConfig n (by have := n_ge_three_of_lb ht hn; omega) where
  lt i j := mkLt t n choice i.val j.val
  pole i := mkPole t n i.val
  root i := ⟨mkRootVal t n choice i.val, by
    have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
      have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
      rw [this, Nat.mul_add]; omega
    have hs := classify_sound t n ht hn i.val i.isLt
    unfold mkRootVal
    cases hcl : classify t n i.val with
    | chain r k =>
      rw [hcl] at hs
      exact polePos_lt_n t n (2 * t - 1 - k) ht hn (by omega)
    | pole0 =>
      exact polePos_lt_n t n 0 ht hn (by omega)
    | lastFree =>
      rw [hcl] at hs; dsimp only []; omega
    | free idx =>
      rw [hcl] at hs
      dsimp only []
      simp only [hs.1, ↓reduceDIte]
      exact polePos_lt_n t n (2 * (choice ⟨idx, hs.1⟩).val) ht hn (by
        have := (choice ⟨idx, hs.1⟩).isLt; omega)⟩
  irrefl i := by
    have hs := classify_sound t n ht hn i.val i.isLt
    unfold mkLt
    cases hcl : classify t n i.val with
    | chain r k => simp
    | pole0 => rfl
    | lastFree => rfl
    | free idx =>
      rw [hcl] at hs
      simp only [hs.1, ↓reduceDIte, decide_eq_false_iff_not]
      intro heq
      have hce := (choice ⟨idx, hs.1⟩).isLt
      by_cases hc0 : (choice ⟨idx, hs.1⟩).val = 0
      · rw [hc0] at heq
        rw [heq, classify_polePos_zero t n ht hn] at hcl; cases hcl
      · rw [heq, classify_polePos_pos t n (2 * (choice ⟨idx, hs.1⟩).val) ht hn (by omega) (by omega)] at hcl
        cases hcl
  trans i j k hij hjk := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hsj := classify_sound t n ht hn j.val j.isLt
    have hsk := classify_sound t n ht hn k.val k.isLt
    unfold mkLt at hij hjk ⊢
    cases hci : classify t n i.val <;> rw [hci] at hsi hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hsj hij hjk
      · cases hck : classify t n k.val <;> rw [hck] at hsk hjk
        · simp only [decide_eq_true_eq] at hij hjk ⊢
          exact ⟨hij.1.trans hjk.1, Nat.lt_trans hij.2 hjk.2⟩
        · cases hjk
        · cases hjk
        · cases hjk
      · cases hij
      · cases hij
      · cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · rename_i idx
      simp only [hsi.1, ↓reduceDIte, decide_eq_true_eq] at hij
      -- j = polePos (2 * c), which is a root, so hjk is impossible!
      have hce := (choice ⟨idx, hsi.1⟩).isLt
      by_cases hc0 : (choice ⟨idx, hsi.1⟩).val = 0
      · rw [hc0] at hij
        have hcj := classify_polePos_zero t n ht hn
        rw [← hij] at hcj
        rw [hcj] at hjk
        cases hck : classify t n k.val <;> rw [hck] at hjk <;> cases hjk
      · have hcj := classify_polePos_pos t n (2 * (choice ⟨idx, hsi.1⟩).val) ht hn (by omega) (by omega)
        rw [← hij] at hcj
        rw [hcj] at hjk
        cases hck : classify t n k.val <;> rw [hck] at hsk hjk
        · simp only [decide_eq_true_eq] at hjk
          omega
        · cases hjk
        · cases hjk
        · cases hjk
  anc_total i j k hij hik := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hsj := classify_sound t n ht hn j.val j.isLt
    have hsk := classify_sound t n ht hn k.val k.isLt
    unfold mkLt at hij hik ⊢
    cases hci : classify t n i.val <;> rw [hci] at hsi hij hik
    · cases hcj : classify t n j.val <;> rw [hcj] at hsj hij
      · cases hck : classify t n k.val <;> rw [hck] at hsk hik
        · simp only [decide_eq_true_eq] at hij hik
          rename_i ri ki rj kj rk kk
          have hkj : kj = kk := hij.1.symm.trans hik.1
          match Nat.lt_trichotomy rj rk with
          | Or.inl hlt => exact Or.inr (Or.inl (by simp [hkj, hlt]))
          | Or.inr (Or.inl heq) =>
            left; apply Fin.ext; rw [hsj.2.2.2, hsk.2.2.2, heq, hkj]
          | Or.inr (Or.inr hgt) => exact Or.inr (Or.inr (by simp [hkj, hgt]))
        · cases hik
        · cases hik
        · cases hik
      · cases hij
      · cases hij
      · cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · rename_i idx
      simp only [hsi.1, ↓reduceDIte, decide_eq_true_eq] at hij hik
      left; apply Fin.ext; exact hij.trans hik.symm
  root_max i j := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hsj := classify_sound t n ht hn j.val j.isLt
    dsimp only []
    unfold mkLt mkRootVal
    cases hci : classify t n i.val <;> rw [hci] at hsi <;> dsimp only []
    · rename_i ri ki
      rw [classify_polePos_pos t n (2 * t - 1 - ki) ht hn (by omega) (by omega)]
      cases hcj : classify t n j.val <;> rw [hcj] at hsj
      · dsimp only []; simp only [decide_eq_false_iff_not]; omega
    · rw [classify_polePos_zero t n ht hn]
    · have hcl : classify t n (n - t * (2 * t - 1) - 2) = Region.lastFree := by
        rw [← hsi.2]; exact hci
      rw [hcl]
    · rename_i idx
      simp only [hsi.1, ↓reduceDIte]
      have hce := (choice ⟨idx, hsi.1⟩).isLt
      by_cases hc0 : (choice ⟨idx, hsi.1⟩).val = 0
      · rw [hc0, classify_polePos_zero t n ht hn]
      · rw [classify_polePos_pos t n (2 * (choice ⟨idx, hsi.1⟩).val) ht hn (by omega) (by omega)]
        cases hcj : classify t n j.val <;> rw [hcj] at hsj
        · dsimp only []; simp only [decide_eq_false_iff_not]; omega
  le_root i := by
    suffices h : i.val = mkRootVal t n choice i.val ∨
        mkLt t n choice i.val (mkRootVal t n choice i.val) = true by
      cases h with
      | inl heq => left; exact Fin.ext heq
      | inr hlt => right; exact hlt
    have hsi := classify_sound t n ht hn i.val i.isLt
    unfold mkLt mkRootVal
    cases hci : classify t n i.val <;> rw [hci] at hsi <;> dsimp only []
    · rename_i ri ki
      rw [classify_polePos_pos t n (2 * t - 1 - ki) ht hn (by omega) (by omega)]
      by_cases htop : ri = 2 * t - 1 - ki
      · left; rw [hsi.2.2.2, htop]
        simp only [polePos, show 2 * t - 1 - ki ≠ 0 by omega, ↓reduceIte]
        omega
      · right; simp only [decide_eq_true_eq]; omega
    · left; simp [polePos, hsi]
    · left; exact hsi.2
    · rename_i idx
      right
      simp only [hsi.1, ↓reduceDIte]
      cases classify t n (polePos t n (2 * (choice ⟨idx, hsi.1⟩).val)) <;> simp
  pole_even := by
    rw [mkPole_count t n ht hn]
    omega
  two_pole_nests := by
    refine ⟨⟨polePos t n 0, polePos_lt_n t n 0 ht hn (by omega)⟩,
            ⟨polePos t n (2 * t - 1), polePos_lt_n t n (2 * t - 1) ht hn (by omega)⟩, ?_, ?_, ?_⟩
    · exact (mkPole_iff t n ht hn _ (polePos_lt_n t n 0 ht hn (by omega))).mpr ⟨0, by omega, rfl⟩
    · exact (mkPole_iff t n ht hn _ (polePos_lt_n t n (2 * t - 1) ht hn (by omega))).mpr ⟨2 * t - 1, by omega, rfl⟩
    · intro heq
      have hv := congrArg Fin.val heq
      dsimp only [mkRootVal] at hv
      rw [classify_polePos_zero t n ht hn,
          classify_polePos_pos t n (2 * t - 1) ht hn (by omega) (by omega)] at hv
      dsimp only [] at hv
      have h0 : 2 * t - 1 - (2 * t - 1 - (2 * t - 1)) = 2 * t - 1 := by omega
      rw [h0] at hv
      have := polePos_injective t n ht hn (by omega) (by omega) hv
      omega
  pole_up i j hij hpi := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hsj := classify_sound t n ht hn j.val j.isLt
    unfold mkLt at hij
    unfold mkPole at hpi ⊢
    cases hci : classify t n i.val <;> rw [hci] at hsi hij hpi
    · cases hcj : classify t n j.val <;> rw [hcj] at hsj hij
      · dsimp only [] at hij hpi; simp only [decide_eq_true_eq] at hij hpi
        omega
      · cases hij
      · cases hij
    · cases hij
    · cases hpi
    · cases hpi
  pole_chain i j hr hpi hpj := by
    obtain ⟨ri, hri, hieq⟩ := (mkPole_iff t n ht hn i.val i.isLt).mp hpi
    obtain ⟨rj, hrj, hjeq⟩ := (mkPole_iff t n ht hn j.val j.isLt).mp hpj
    have hrv := congrArg Fin.val hr
    dsimp only [mkRootVal] at hrv
    have hroot_pole : ∀ r < 2 * t,
        (match classify t n (polePos t n r) with
         | Region.chain _ k => polePos t n (2 * t - 1 - k)
         | Region.pole0 => polePos t n 0
         | Region.lastFree => n - t * (2 * t - 1) - 2
         | Region.free idx => if h : idx < n - t * (2 * t + 1) - 1 then polePos t n (2 * (choice ⟨idx, h⟩).val) else polePos t n r)
        = polePos t n r := by
      intro r hr'
      by_cases hr0 : r = 0
      · subst hr0; rw [classify_polePos_zero t n ht hn]
      · rw [classify_polePos_pos t n r ht hn (by omega) hr']
        dsimp only []
        congr 1; omega
    rw [hieq, hjeq, hroot_pole ri hri, hroot_pole rj hrj] at hrv
    left; apply Fin.ext; rw [hieq, hjeq, hrv]
  zero_omit := by
    have hn3 := n_ge_three_of_lb ht hn
    have hp : (predFin (⟨0, by omega⟩ : Fin n)).val = polePos t n (2 * t - 1) := by
      rw [polePos_last t n ht hn]
      change (0 + n - 1) % n = n - 1
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
    rw [hp]
    exact (mkPole_iff t n ht hn _ (polePos_lt_n t n (2 * t - 1) ht hn (by omega))).mpr ⟨2 * t - 1, by omega, rfl⟩
  omit_anc_iff i hi0 := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hc0 : classify t n 0 = Region.chain 0 0 := by
      unfold classify; simp [show 0 < 2 * t - 1 by omega]
    have hlt_iff : mkLt t n choice 0 i.val = true ↔ ∃ r, 1 ≤ r ∧ r < 2 * t ∧ i.val = arcStart t n r := by
      unfold mkLt; rw [hc0]
      cases hci : classify t n i.val <;> rw [hci] at hsi
      · simp only [decide_eq_true_eq]
        constructor
        · rintro ⟨hk0, hrpos⟩
          exact ⟨_, hrpos, hsi.1, by rw [hsi.2.2.2, ← hk0, Nat.add_zero]⟩
        · rintro ⟨r', hr'1, hr'2, hieq⟩
          have hc' := classify_chain_pos t n ht hn r' 0 hr'1 hr'2 (by omega)
          rw [Nat.add_zero, ← hieq] at hc'
          rw [hc'] at hci; injection hci with hreq hkeq
          exact ⟨hkeq, by omega⟩
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨r', hr'1, hr'2, hieq⟩
        have hc' := classify_chain_pos t n ht hn r' 0 hr'1 hr'2 (by omega)
        rw [Nat.add_zero, ← hieq] at hc'
        rw [hc'] at hci; cases hci
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨r', hr'1, hr'2, hieq⟩
        have hc' := classify_chain_pos t n ht hn r' 0 hr'1 hr'2 (by omega)
        rw [Nat.add_zero, ← hieq] at hc'
        rw [hc'] at hci; cases hci
      · simp only [Bool.false_eq_true, false_iff]
        rintro ⟨r', hr'1, hr'2, hieq⟩
        have hc' := classify_chain_pos t n ht hn r' 0 hr'1 hr'2 (by omega)
        rw [Nat.add_zero, ← hieq] at hc'
        rw [hc'] at hci; cases hci
    rw [hlt_iff, mkPole_iff t n ht hn (predFin i).val (predFin i).isLt]
    have hi_pos : 0 < i.val := by
      have : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
      omega
    have hpred : (predFin i).val = i.val - 1 := by
      change (i.val + n - 1) % n = i.val - 1
      have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hpred]
    constructor
    · rintro ⟨r, hr1, hr2, hieq⟩
      refine ⟨r - 1, by omega, ?_⟩
      have hps := polePos_succ_eq_arcStart t n (r - 1) ht hn (by omega)
      have h1 : r - 1 + 1 = r := by omega
      rw [h1] at hps
      omega
    · rintro ⟨r, hr, hpeq⟩
      by_cases hrlast : r = 2 * t - 1
      · exfalso
        rw [hrlast, polePos_last t n ht hn] at hpeq
        have := i.isLt; omega
      · refine ⟨r + 1, by omega, by omega, ?_⟩
        have hps := polePos_succ_eq_arcStart t n r ht hn (by omega)
        omega
  fwd_no_pole i j hij hpj := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hsj := classify_sound t n ht hn j.val j.isLt
    unfold mkLt at hij ⊢
    unfold mkPole at hpj
    cases hci : classify t n i.val <;> rw [hci] at hsi hij
    · rename_i ri ki
      cases hcj : classify t n j.val <;> rw [hcj] at hsj hij hpj
      · rename_i rj kj
        simp only [decide_eq_true_eq] at hij
        simp only [decide_eq_false_iff_not] at hpj
        have hkj : ki = kj := hij.1
        have hlt_r : ri < rj := hij.2
        have hrj_lt : rj + kj + 1 < 2 * t := by omega
        have hri_lt : ri + ki + 1 < 2 * t := by omega
        have hnot0_i : ¬ (ri = 0 ∧ ki = 2 * t - 2) := by omega
        have hnot0_j : ¬ (rj = 0 ∧ kj = 2 * t - 2) := by omega
        have hsi' : classify t n (succFin i).val = Region.chain ri (ki + 1) := by
          change classify t n ((i.val + 1) % n) = _
          rw [hsi.2.2.2]
          exact classify_succ_chain_nonpole t n ri ki ht hn hsi.1 hri_lt hnot0_i
        have hsj' : classify t n (succFin j).val = Region.chain rj (kj + 1) := by
          change classify t n ((j.val + 1) % n) = _
          rw [hsj.2.2.2]
          exact classify_succ_chain_nonpole t n rj kj ht hn hsj.1 hrj_lt hnot0_j
        rw [hsi', hsj']
        simp only [decide_eq_true_eq]
        exact ⟨by omega, hlt_r⟩
      · cases hij
      · cases hij
      · cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · rename_i idx
      simp only [hsi.1, ↓reduceDIte, decide_eq_true_eq] at hij
      -- j = polePos (2 * c) has pole = true, contradicting hpj!
      have hce := (choice ⟨idx, hsi.1⟩).isLt
      have hpt : mkPole t n j.val = true :=
        (mkPole_iff t n ht hn j.val j.isLt).mpr ⟨2 * (choice ⟨idx, hsi.1⟩).val, by omega, hij⟩
      unfold mkPole at hpt; rw [hpt] at hpj; cases hpj
  fwd_pole_not_lt i j hij hpj := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hsj := classify_sound t n ht hn j.val j.isLt
    obtain ⟨rj, hrj, hjeq⟩ := (mkPole_iff t n ht hn j.val j.isLt).mp hpj
    have hsucc_j := classify_succ_pole t n rj ht hn hrj
    have hsucc_j' : classify t n (succFin j).val =
        if rj + 1 < 2 * t then Region.chain (rj + 1) 0 else Region.chain 0 0 := by
      change classify t n ((j.val + 1) % n) = _
      rw [hjeq]; exact hsucc_j
    have hsucc_j_k0 : ∃ rj', classify t n (succFin j).val = Region.chain rj' 0 := by
      rw [hsucc_j']; split <;> exact ⟨_, rfl⟩
    unfold mkLt at hij ⊢
    cases hci : classify t n i.val <;> rw [hci] at hsi hij
    · rename_i ri ki
      -- j = polePos rj (rj >= 1 since chain < j), so rj + ki = 2*t - 1, ri < rj
      have hrj1 : 1 ≤ rj := by
        cases hcj : classify t n j.val <;> rw [hcj] at hij
        · by_cases h0 : rj = 0
          · subst h0; rw [hjeq, classify_polePos_zero t n ht hn] at hcj; cases hcj
          · omega
        · cases hij
        · cases hij
        · cases hij
      have hcj := classify_polePos_pos t n rj ht hn hrj1 hrj
      rw [← hjeq] at hcj
      rw [hcj] at hij
      simp only [decide_eq_true_eq] at hij
      by_cases hend0 : ri = 0 ∧ ki = 2 * t - 2
      · -- succ i = 2*t - 1, which is free 0, lastFree, or pole0!
        have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
          have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
          rw [this, Nat.mul_add]; omega
        have hi_val : i.val = 2 * t - 2 := by
          rw [hsi.2.2.2, hend0.1, hend0.2]; simp [arcStart]
        have hsi_val : (succFin i).val = 2 * t - 1 := by
          change (i.val + 1) % n = 2 * t - 1
          rw [hi_val, Nat.mod_eq_of_lt (by omega)]; omega
        -- Here rj = 1, so succ j = arcStart 2 (NOT a pole since rj + 1 = 2 < 2*t if t >= 2, or = 0 if t = 1)
        -- In fact, (succFin j).val = arcStart (rj+1) (or 0), NEVER polePos (2 * c)!
        have hrj_eq1 : rj = 1 := by omega
        cases hcsi : classify t n (succFin i).val
        · -- Cannot be chain!
          exfalso
          have hcl_2t : classify t n (2 * t - 1) = _ := rfl
          unfold classify at hcsi
          rw [hsi_val] at hcsi
          have hlt1 : ¬ (2 * t - 1 < 2 * t - 1) := by omega
          simp only [hlt1, ↓reduceIte] at hcsi
          split at hcsi
          · cases hcsi
          · split at hcsi
            · cases hcsi
            · split at hcsi
              · cases hcsi
              · omega
        · obtain ⟨rj', hrj'⟩ := hsucc_j_k0; rw [hrj']
        · obtain ⟨rj', hrj'⟩ := hsucc_j_k0; rw [hrj']
        · rename_i idx
          have hssi := classify_sound t n ht hn (succFin i).val (succFin i).isLt
          rw [hcsi] at hssi
          simp only [hssi.1, ↓reduceDIte, decide_eq_false_iff_not]
          intro heq
          -- succ j = polePos (2*c), but succ j has k = 0, so either 2*c = 0 (pole0) or 2*c = 2*t - 1 (odd!)
          have hce := (choice ⟨idx, hssi.1⟩).isLt
          by_cases hc0 : (choice ⟨idx, hssi.1⟩).val = 0
          · rw [hc0] at heq
            obtain ⟨rj', hrj'⟩ := hsucc_j_k0
            rw [heq, classify_polePos_zero t n ht hn] at hrj'; cases hrj'
          · obtain ⟨rj', hrj'⟩ := hsucc_j_k0
            rw [heq, classify_polePos_pos t n (2 * (choice ⟨idx, hssi.1⟩).val) ht hn (by omega) (by omega)] at hrj'
            injection hrj' with _ hk0
            omega
      · have hsi' : classify t n (succFin i).val = Region.chain ri (ki + 1) := by
          change classify t n ((i.val + 1) % n) = _
          rw [hsi.2.2.2]
          exact classify_succ_chain_nonpole t n ri ki ht hn hsi.1 (by omega) hend0
        obtain ⟨rj', hrj'⟩ := hsucc_j_k0
        rw [hsi', hrj']
        simp only [decide_eq_false_iff_not]; omega
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · rename_i idx
      have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
        have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
        rw [this, Nat.mul_add]; omega
      -- succ i is either free (idx + 1) or lastFree!
      have hsi_val : (succFin i).val = (2 * t - 1) + idx + 1 := by
        change (i.val + 1) % n = _
        rw [hsi.2, Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : idx + 1 = n - t * (2 * t + 1) - 1
      · have hcl_si : classify t n (succFin i).val = Region.lastFree := by
          have h3 : (succFin i).val = n - t * (2 * t - 1) - 2 := by omega
          rw [h3]; exact classify_lastFree_eq t n ht (by omega)
        rw [hcl_si]
      · have hlt_m : idx + 1 < n - t * (2 * t + 1) - 1 := by omega
        have hcl_si : classify t n (succFin i).val = Region.free (idx + 1) := by
          rw [hsi_val]; unfold classify
          have h1 : ¬ ((2 * t - 1) + idx + 1 < 2 * t - 1) := by omega
          have h2 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 1) := by omega
          have h3 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 2) := by omega
          have h4 : (2 * t - 1) + idx + 1 < n - t * (2 * t - 1) - 2 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          congr 1; omega
        rw [hcl_si]
        obtain ⟨rj', hrj'⟩ := hsucc_j_k0
        rw [hrj']
        simp only [hlt_m, ↓reduceDIte, decide_eq_false_iff_not]
        intro heq
        have hce := (choice ⟨idx + 1, hlt_m⟩).isLt
        by_cases hc0 : (choice ⟨idx + 1, hlt_m⟩).val = 0
        · rw [hc0] at heq
          rw [heq, classify_polePos_zero t n ht hn] at hrj'; cases hrj'
        · rw [heq, classify_polePos_pos t n (2 * (choice ⟨idx + 1, hlt_m⟩).val) ht hn (by omega) (by omega)] at hrj'
          injection hrj' with _ hk0
          omega
  fwd_pole_rev i j hij hpi _ := by
    -- Every pole is a root, so `lt i j = true` and `pole i = true` is impossible!
    exfalso
    obtain ⟨ri, hri, hieq⟩ := (mkPole_iff t n ht hn i.val i.isLt).mp hpi
    have hsj := classify_sound t n ht hn j.val j.isLt
    unfold mkLt at hij
    by_cases h0 : ri = 0
    · subst h0
      rw [hieq, classify_polePos_zero t n ht hn] at hij
      cases classify t n j.val <;> cases hij
    · rw [hieq, classify_polePos_pos t n ri ht hn (by omega) hri] at hij
      cases hcj : classify t n j.val <;> rw [hcj] at hsj hij
      · simp only [decide_eq_true_eq] at hij; omega
      · cases hij
      · cases hij
      · cases hij
  fwd_pole_incomp i j hij _ hpj := by
    -- We need `mkLt (succFin j) (succFin i) = false`!
    -- Since `j` is a pole, `succFin j` classifies as `Region.chain rj' 0`,
    -- while `succFin i` is either `chain ri (ki + 1)` (k > 0!), `free`, `lastFree`, or `pole0`!
    have hsi := classify_sound t n ht hn i.val i.isLt
    obtain ⟨rj, hrj, hjeq⟩ := (mkPole_iff t n ht hn j.val j.isLt).mp hpj
    have hsucc_j' : classify t n (succFin j).val =
        if rj + 1 < 2 * t then Region.chain (rj + 1) 0 else Region.chain 0 0 := by
      change classify t n ((j.val + 1) % n) = _
      rw [hjeq]; exact classify_succ_pole t n rj ht hn hrj
    have hsucc_j_k0 : ∃ rj', classify t n (succFin j).val = Region.chain rj' 0 := by
      rw [hsucc_j']; split <;> exact ⟨_, rfl⟩
    obtain ⟨rj', hrj'⟩ := hsucc_j_k0
    unfold mkLt at hij ⊢
    rw [hrj']
    cases hci : classify t n i.val <;> rw [hci] at hsi hij
    · rename_i ri ki
      have hrj1 : 1 ≤ rj := by
        cases hcj : classify t n j.val <;> rw [hcj] at hij
        · by_cases h0 : rj = 0
          · subst h0; rw [hjeq, classify_polePos_zero t n ht hn] at hcj; cases hcj
          · omega
        · cases hij
        · cases hij
        · cases hij
      have hcj := classify_polePos_pos t n rj ht hn hrj1 hrj
      rw [← hjeq] at hcj; rw [hcj] at hij
      simp only [decide_eq_true_eq] at hij
      by_cases hend0 : ri = 0 ∧ ki = 2 * t - 2
      · have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
          have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
          rw [this, Nat.mul_add]; omega
        have hi_val : i.val = 2 * t - 2 := by
          rw [hsi.2.2.2, hend0.1, hend0.2]; simp [arcStart]
        have hsi_val : (succFin i).val = 2 * t - 1 := by
          change (i.val + 1) % n = 2 * t - 1
          rw [hi_val, Nat.mod_eq_of_lt (by omega)]; omega
        cases hcsi : classify t n (succFin i).val
        · exfalso
          unfold classify at hcsi; rw [hsi_val] at hcsi
          have hlt1 : ¬ (2 * t - 1 < 2 * t - 1) := by omega
          simp only [hlt1, ↓reduceIte] at hcsi
          split at hcsi
          · cases hcsi
          · split at hcsi
            · cases hcsi
            · split at hcsi
              · cases hcsi
              · omega
        · rfl
        · rfl
        · rfl
      · have hsi' : classify t n (succFin i).val = Region.chain ri (ki + 1) := by
          change classify t n ((i.val + 1) % n) = _
          rw [hsi.2.2.2]
          exact classify_succ_chain_nonpole t n ri ki ht hn hsi.1 (by omega) hend0
        rw [hsi']; simp only [decide_eq_false_iff_not]; omega
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · cases hcj : classify t n j.val <;> rw [hcj] at hij <;> cases hij
    · rename_i idx
      have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
        have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
        rw [this, Nat.mul_add]; omega
      have hsi_val : (succFin i).val = (2 * t - 1) + idx + 1 := by
        change (i.val + 1) % n = _
        rw [hsi.2, Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : idx + 1 = n - t * (2 * t + 1) - 1
      · have hcl_si : classify t n (succFin i).val = Region.lastFree := by
          have h3 : (succFin i).val = n - t * (2 * t - 1) - 2 := by omega
          rw [h3]; exact classify_lastFree_eq t n ht (by omega)
        rw [hcl_si]
      · have hlt_m : idx + 1 < n - t * (2 * t + 1) - 1 := by omega
        have hcl_si : classify t n (succFin i).val = Region.free (idx + 1) := by
          rw [hsi_val]; unfold classify
          have h1 : ¬ ((2 * t - 1) + idx + 1 < 2 * t - 1) := by omega
          have h2 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 1) := by omega
          have h3 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 2) := by omega
          have h4 : (2 * t - 1) + idx + 1 < n - t * (2 * t - 1) - 2 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          congr 1; omega
        rw [hcl_si]
  inj_no_pole i j hij hroot hpj hsij := by
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hsj := classify_sound t n ht hn j.val j.isLt
    have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
      have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
      rw [this, Nat.mul_add]; omega
    have hrv := congrArg Fin.val hroot
    dsimp only [mkRootVal] at hrv
    unfold mkPole at hpj
    unfold mkLt at hsij ⊢
    cases hcj : classify t n j.val <;> rw [hcj] at hsj hrv hpj
    · rename_i rj kj
      simp only [decide_eq_false_iff_not] at hpj
      -- Since j is a non-pole chain element, check succ j!
      by_cases hend0_j : rj = 0 ∧ kj = 2 * t - 2
      · -- Then root j = polePos 1, and succ j = 2*t - 1 (free 0, lastFree, or pole0).
        -- Wait: if succ j = pole0 (when L1 = 2*t), no free vertices exist, so nothing can be < pole0!
        -- And if succ j = free 0 or lastFree, nothing can be < succ j!
        exfalso
        have hj_val : j.val = 2 * t - 2 := by
          rw [hsj.2.2.2, hend0_j.1, hend0_j.2]; simp [arcStart]
        have hsj_val : (succFin j).val = 2 * t - 1 := by
          change (j.val + 1) % n = 2 * t - 1
          rw [hj_val, Nat.mod_eq_of_lt (by omega)]; omega
        cases hcsj : classify t n (succFin j).val <;> rw [hcsj] at hsij
        · unfold classify at hcsj; rw [hsj_val] at hcsj
          have hlt1 : ¬ (2 * t - 1 < 2 * t - 1) := by omega
          simp only [hlt1, ↓reduceIte] at hcsj
          split at hcsj
          · cases hcsj
          · split at hcsj
            · cases hcsj
            · split at hcsj
              · cases hcsj
              · omega
        · -- succ j = pole0, so L1 = 2*t (M = 0), so no free vertices exist!
          cases hcsi : classify t n (succFin i).val <;> rw [hcsi] at hsij
          · cases hsij
          · cases hsij
          · cases hsij
          · rename_i idx'
            have hssi := classify_sound t n ht hn (succFin i).val (succFin i).isLt
            rw [hcsi] at hssi
            have hssj := classify_sound t n ht hn (succFin j).val (succFin j).isLt
            rw [hcsj] at hssj
            omega
        · cases hcsi : classify t n (succFin i).val <;> rw [hcsi] at hsij
          · cases hsij
          · cases hsij
          · cases hsij
          · rename_i idx'
            have hssi := classify_sound t n ht hn (succFin i).val (succFin i).isLt
            rw [hcsi] at hssi
            simp only [hssi.1, ↓reduceDIte, decide_eq_true_eq] at hsij
            have hce := (choice ⟨idx', hssi.1⟩).isLt
            by_cases hc0 : (choice ⟨idx', hssi.1⟩).val = 0
            · rw [hc0] at hsij; rw [hsij, classify_polePos_zero t n ht hn] at hcsj; cases hcsj
            · rw [hsij, classify_polePos_pos t n (2 * (choice ⟨idx', hssi.1⟩).val) ht hn (by omega) (by omega)] at hcsj
              cases hcsj
        · cases hcsi : classify t n (succFin i).val <;> rw [hcsi] at hsij
          · cases hsij
          · cases hsij
          · cases hsij
          · rename_i idx'
            have hssi := classify_sound t n ht hn (succFin i).val (succFin i).isLt
            rw [hcsi] at hssi
            simp only [hssi.1, ↓reduceDIte, decide_eq_true_eq] at hsij
            have hce := (choice ⟨idx', hssi.1⟩).isLt
            by_cases hc0 : (choice ⟨idx', hssi.1⟩).val = 0
            · rw [hc0] at hsij; rw [hsij, classify_polePos_zero t n ht hn] at hcsj; cases hcsj
            · rw [hsij, classify_polePos_pos t n (2 * (choice ⟨idx', hssi.1⟩).val) ht hn (by omega) (by omega)] at hcsj
              cases hcsj
      · -- Normal case: succ j = chain rj (kj + 1)
        have hsj' : classify t n (succFin j).val = Region.chain rj (kj + 1) := by
          change classify t n ((j.val + 1) % n) = _
          rw [hsj.2.2.2]
          exact classify_succ_chain_nonpole t n rj kj ht hn hsj.1 (by omega) hend0_j
        rw [hsj'] at hsij
        cases hci : classify t n i.val <;> rw [hci] at hsi hrv
        · rename_i ri ki
          have hki_eq : ki = kj := by
            have := polePos_injective t n ht hn (by omega) (by omega) hrv
            omega
          -- i and j have the same k! Check if i is a pole or not.
          by_cases hpi : ri + ki = 2 * t - 1
          · exfalso
            have hieq : i.val = polePos t n ri := by
              rw [hsi.2.2.2]; simp only [polePos, show ri ≠ 0 by omega, ↓reduceIte]; omega
            have hsi' : classify t n (succFin i).val =
                if ri + 1 < 2 * t then Region.chain (ri + 1) 0 else Region.chain 0 0 := by
              change classify t n ((i.val + 1) % n) = _
              rw [hieq]; exact classify_succ_pole t n ri ht hn hsi.1
            by_cases hri_lt : ri + 1 < 2 * t
            · simp only [hri_lt, ↓reduceIte] at hsi'
              rw [hsi'] at hsij
              dsimp only [] at hsij; simp only [decide_eq_true_eq] at hsij; omega
            · simp only [hri_lt, ↓reduceIte] at hsi'
              rw [hsi'] at hsij
              dsimp only [] at hsij; simp only [decide_eq_true_eq] at hsij; omega
          · have hend0_i : ¬ (ri = 0 ∧ ki = 2 * t - 2) := by
              rintro ⟨hri0, hki2⟩
              omega
            have hsi' : classify t n (succFin i).val = Region.chain ri (ki + 1) := by
              change classify t n ((i.val + 1) % n) = _
              rw [hsi.2.2.2]
              exact classify_succ_chain_nonpole t n ri ki ht hn hsi.1 (by omega) hend0_i
            rw [hsi'] at hsij
            simp only [decide_eq_true_eq] at hsij ⊢
            exact ⟨hki_eq, hsij.2⟩
        · exfalso
          dsimp only [] at hrv
          have := polePos_injective t n ht hn (by omega) (by omega) hrv
          omega
        · exfalso
          dsimp only [] at hrv
          have hcl := classify_polePos_pos t n (2 * t - 1 - kj) ht hn (by omega) (by omega)
          rw [← hrv, ← hsi.2, hci] at hcl; cases hcl
        · exfalso
          rename_i idx
          dsimp only [] at hrv
          simp only [hsi.1, ↓reduceDIte] at hrv
          have hce := (choice ⟨idx, hsi.1⟩).isLt
          have heven : 2 * (choice ⟨idx, hsi.1⟩).val = 2 * t - 1 - kj :=
            polePos_injective t n ht hn (by omega) (by omega) hrv
          have hsi_val : (succFin i).val = (2 * t - 1) + idx + 1 := by
            change (i.val + 1) % n = _
            rw [hsi.2, Nat.mod_eq_of_lt (by omega)]
          by_cases hlast : idx + 1 = n - t * (2 * t + 1) - 1
          · have hcl_si : classify t n (succFin i).val = Region.lastFree := by
              have h3 : (succFin i).val = n - t * (2 * t - 1) - 2 := by omega
              rw [h3]; exact classify_lastFree_eq t n ht (by omega)
            rw [hcl_si] at hsij; cases hsij
          · have hlt_m : idx + 1 < n - t * (2 * t + 1) - 1 := by omega
            have hcl_si : classify t n (succFin i).val = Region.free (idx + 1) := by
              rw [hsi_val]; unfold classify
              have h1 : ¬ ((2 * t - 1) + idx + 1 < 2 * t - 1) := by omega
              have h2 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 1) := by omega
              have h3 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 2) := by omega
              have h4 : (2 * t - 1) + idx + 1 < n - t * (2 * t - 1) - 2 := by omega
              simp only [h1, h2, h3, h4, ↓reduceIte]
              congr 1; omega
            rw [hcl_si] at hsij
            simp only [hlt_m, ↓reduceDIte, decide_eq_true_eq] at hsij
            have hce' := (choice ⟨idx + 1, hlt_m⟩).isLt
            by_cases hc0' : (choice ⟨idx + 1, hlt_m⟩).val = 0
            · rw [hc0'] at hsij
              rw [hsij, classify_polePos_zero t n ht hn] at hsj'; cases hsj'
            · rw [hsij, classify_polePos_pos t n (2 * (choice ⟨idx + 1, hlt_m⟩).val) ht hn (by omega) (by omega)] at hsj'
              injection hsj' with hreq hkeq
              -- hkeq : 2*t - 1 - 2*c' = kj + 1, while heven : 2*c = 2*t - 1 - kj!
              -- So 2*c - 1 = 2*c' — EVEN = ODD, IMPOSSIBLE!
              omega
    · -- j = pole0 has pole = true, contradicting hpj
      cases hpj
    · -- j = lastFree: succ j = pole0, and only i = lastFree has root = L1 - 2, contradicting i ≠ j!
      exfalso
      cases hci : classify t n i.val <;> rw [hci] at hsi hrv <;> dsimp only [] at hrv
      · rename_i ri ki
        have hcl := classify_polePos_pos t n (2 * t - 1 - ki) ht hn (by omega) (by omega)
        rw [hrv, ← hsj.2, hcj] at hcl; cases hcl
      · have hcl := classify_polePos_zero t n ht hn
        rw [hrv, ← hsj.2, hcj] at hcl; cases hcl
      · exact hij (Fin.ext (hsi.2.trans hsj.2.symm))
      · rename_i idx
        simp only [hsi.1, ↓reduceDIte] at hrv
        have hce := (choice ⟨idx, hsi.1⟩).isLt
        by_cases hc0 : (choice ⟨idx, hsi.1⟩).val = 0
        · rw [hc0] at hrv
          have hcl := classify_polePos_zero t n ht hn
          rw [hrv, ← hsj.2, hcj] at hcl; cases hcl
        · have hcl := classify_polePos_pos t n (2 * (choice ⟨idx, hsi.1⟩).val) ht hn (by omega) (by omega)
          rw [hrv, ← hsj.2, hcj] at hcl; cases hcl
    · -- j = free idx: succ j is free (idx+1) or lastFree, so nothing can be < succ j!
      exfalso
      rename_i idx
      have hsj_val : (succFin j).val = (2 * t - 1) + idx + 1 := by
        change (j.val + 1) % n = _
        rw [hsj.2, Nat.mod_eq_of_lt (by omega)]
      have hsj_not_pole : ∀ r < 2 * t, (succFin j).val ≠ polePos t n r := by
        intro r hr heq
        have hlt_p : (succFin j).val < polePos t n 0 := by
          simp only [polePos, ↓reduceIte]; omega
        by_cases hr0 : r = 0
        · subst hr0; omega
        · have hlt0 := polePos_strictMono t n ht hn 0 r (by omega) hr
          omega
      by_cases hlast : idx + 1 = n - t * (2 * t + 1) - 1
      · have hcl_sj : classify t n (succFin j).val = Region.lastFree := by
          have h3 : (succFin j).val = n - t * (2 * t - 1) - 2 := by omega
          rw [h3]; exact classify_lastFree_eq t n ht (by omega)
        rw [hcl_sj] at hsij
        cases hcsi : classify t n (succFin i).val <;> rw [hcsi] at hsij
        · cases hsij
        · cases hsij
        · cases hsij
        · rename_i idx'
          have hssi := classify_sound t n ht hn (succFin i).val (succFin i).isLt
          rw [hcsi] at hssi
          simp only [hssi.1, ↓reduceDIte, decide_eq_true_eq] at hsij
          have hce' := (choice ⟨idx', hssi.1⟩).isLt
          exact hsj_not_pole (2 * (choice ⟨idx', hssi.1⟩).val) (by omega) hsij
      · have hlt_m : idx + 1 < n - t * (2 * t + 1) - 1 := by omega
        have hcl_sj : classify t n (succFin j).val = Region.free (idx + 1) := by
          rw [hsj_val]; unfold classify
          have h1 : ¬ ((2 * t - 1) + idx + 1 < 2 * t - 1) := by omega
          have h2 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 1) := by omega
          have h3 : ¬ ((2 * t - 1) + idx + 1 = n - t * (2 * t - 1) - 2) := by omega
          have h4 : (2 * t - 1) + idx + 1 < n - t * (2 * t - 1) - 2 := by omega
          simp only [h1, h2, h3, h4, ↓reduceIte]
          congr 1; omega
        rw [hcl_sj] at hsij
        cases hcsi : classify t n (succFin i).val <;> rw [hcsi] at hsij
        · cases hsij
        · cases hsij
        · cases hsij
        · rename_i idx'
          have hssi := classify_sound t n ht hn (succFin i).val (succFin i).isLt
          rw [hcsi] at hssi
          simp only [hssi.1, ↓reduceDIte, decide_eq_true_eq] at hsij
          have hce' := (choice ⟨idx', hssi.1⟩).isLt
          exact hsj_not_pole (2 * (choice ⟨idx', hssi.1⟩).val) (by omega) hsij
  inj_pole i j hij hroot hpj _ := by
    -- Every pole `j` is the root of its nest, so `root i = root j = j` and `i ≠ j` implies `lt i j = true`!
    obtain ⟨rj, hrj, hjeq⟩ := (mkPole_iff t n ht hn j.val j.isLt).mp hpj
    have hsi := classify_sound t n ht hn i.val i.isLt
    have hrv := congrArg Fin.val hroot
    dsimp only [mkRootVal] at hrv
    have hjroot : mkRootVal t n choice j.val = j.val := by
      unfold mkRootVal
      by_cases h0 : rj = 0
      · subst h0; rw [hjeq, classify_polePos_zero t n ht hn]
      · rw [hjeq, classify_polePos_pos t n rj ht hn (by omega) hrj]
        dsimp only []
        congr 1; omega
    unfold mkRootVal at hjroot
    rw [hjroot] at hrv
    unfold mkLt
    cases hci : classify t n i.val <;> rw [hci] at hsi hrv
    · rename_i ri ki
      -- root i = polePos (2*t - 1 - ki) = j = polePos rj => rj = 2*t - 1 - ki >= 1
      have hrj_eq : rj = 2 * t - 1 - ki :=
        polePos_injective t n ht hn hrj (by omega) (hjeq.symm.trans hrv.symm)
      rw [hjeq, classify_polePos_pos t n rj ht hn (by omega) hrj]
      simp only [decide_eq_true_eq]
      have hne_r : ri ≠ rj := by
        intro heq
        apply hij; apply Fin.ext
        rw [hsi.2.2.2, hjeq, heq]
        simp only [polePos, show rj ≠ 0 by omega, ↓reduceIte]
        omega
      omega
    · -- i = pole0 => j = root i = polePos 0 = i, contradicting hij!
      exfalso
      apply hij; apply Fin.ext
      rw [← hrv, hsi]; simp [polePos]
    · -- i = lastFree => j = L1 - 2 = i, contradicting hij!
      exfalso
      apply hij; apply Fin.ext
      exact hsi.2.trans hrv
    · rename_i idx
      simp only [hsi.1, ↓reduceDIte] at hrv ⊢
      cases classify t n j.val <;> simp [hrv]

/-- Injectivity of `mkConfig` in the choice vector `choice : Fin M → Fin t`. -/
theorem mkConfig_injective (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1))
    {c₁ c₂ : Fin (n - t * (2 * t + 1) - 1) → Fin t}
    (heq : mkConfig t n ht hn c₁ = mkConfig t n ht hn c₂) : c₁ = c₂ := by
  have hL : t * (2 * t - 1) + 2 * t = t * (2 * t + 1) := by
    have : 2 * t + 1 = (2 * t - 1) + 2 := by omega
    rw [this, Nat.mul_add]; omega
  funext idx
  have hxlt : (2 * t - 1) + idx.val < n := by have := idx.isLt; omega
  let x : Fin n := ⟨(2 * t - 1) + idx.val, hxlt⟩
  have hrx : (mkConfig t n ht hn c₁).root x = (mkConfig t n ht hn c₂).root x := by rw [heq]
  have hv := congrArg Fin.val hrx
  dsimp only [mkConfig, mkRootVal] at hv
  have hcl : classify t n x.val = Region.free idx.val := by
    dsimp only [x]; unfold classify
    have h1 : ¬ ((2 * t - 1) + idx.val < 2 * t - 1) := by omega
    have h2 : ¬ ((2 * t - 1) + idx.val = n - t * (2 * t - 1) - 1) := by omega
    have h3 : ¬ ((2 * t - 1) + idx.val = n - t * (2 * t - 1) - 2) := by omega
    have h4 : (2 * t - 1) + idx.val < n - t * (2 * t - 1) - 2 := by have := idx.isLt; omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
    congr 1; omega
  rw [hcl] at hv
  simp only [idx.isLt, ↓reduceDIte] at hv
  have hidx : (⟨idx.val, idx.isLt⟩ : Fin (n - t * (2 * t + 1) - 1)) = idx := Fin.ext rfl
  rw [hidx] at hv
  have h1 := (c₁ idx).isLt
  have h2 := (c₂ idx).isLt
  have heq2 := polePos_injective t n ht hn (by omega) (by omega) hv
  apply Fin.ext; omega

/-- Base-`t` decoding of `Fin (t ^ M)` into `Fin M → Fin t` (injective!). -/
def decodeBase (t : Nat) (ht : t ≥ 1) : (M : Nat) → Fin (t ^ M) → (Fin M → Fin t)
  | 0, _, idx => nomatch idx
  | M + 1, d, idx =>
    if h0 : idx.val = 0 then
      ⟨d.val % t, Nat.mod_lt _ (by omega)⟩
    else
      have hdiv : d.val / t < t ^ M := by
        have hlt : d.val < t * t ^ M := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; exact d.isLt
        exact Nat.div_lt_of_lt_mul hlt
      decodeBase t ht M ⟨d.val / t, hdiv⟩ ⟨idx.val - 1, by omega⟩

theorem decodeBase_injective (t : Nat) (ht : t ≥ 1) :
    ∀ (M : Nat) (d₁ d₂ : Fin (t ^ M)),
      decodeBase t ht M d₁ = decodeBase t ht M d₂ → d₁ = d₂
  | 0, d₁, d₂, _ => by
    apply Fin.ext
    have h1 := d₁.isLt; have h2 := d₂.isLt
    simp only [Nat.pow_zero] at h1 h2; omega
  | M + 1, d₁, d₂, heq => by
    have h0 := congrFun heq ⟨0, Nat.zero_lt_succ M⟩
    simp only [decodeBase, ↓reduceDIte] at h0
    have hmod : d₁.val % t = d₂.val % t := congrArg Fin.val h0
    have hdiv1 : d₁.val / t < t ^ M := by
      have hlt : d₁.val < t * t ^ M := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact d₁.isLt
      exact Nat.div_lt_of_lt_mul hlt
    have hdiv2 : d₂.val / t < t ^ M := by
      have hlt : d₂.val < t * t ^ M := by rw [Nat.mul_comm, ← Nat.pow_succ]; exact d₂.isLt
      exact Nat.div_lt_of_lt_mul hlt
    have hsub : decodeBase t ht M ⟨d₁.val / t, hdiv1⟩ = decodeBase t ht M ⟨d₂.val / t, hdiv2⟩ := by
      funext j
      have hj := congrFun heq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      simp only [decodeBase, Nat.succ_ne_zero, ↓reduceDIte] at hj
      have hsub1 : (⟨j.val + 1 - 1, by omega⟩ : Fin M) = j := Fin.ext (by dsimp)
      rw [hsub1] at hj
      exact hj
    have hq := congrArg Fin.val (decodeBase_injective t ht M _ _ hsub)
    dsimp only [] at hq
    apply Fin.ext
    have e1 := Nat.div_add_mod d₁.val t
    have e2 := Nat.div_add_mod d₂.val t
    rw [← e1, ← e2, hq, hmod]

/-- Theorem 3 (Explicit Super-Exponential Lower Bound):
    For every `t ≥ 1` (corresponding to `h = 2*t` relevant poles) and every period
    `n ≥ t * (2*t + 1) = h*(h+1)/2`, the number of admissible `n`-cycle configurations
    is at least `t ^ (n - t * (2*t + 1) - 1)`. -/
theorem lower_bound (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) :
    CardGe (AdmissibleConfig n (by have := n_ge_three_of_lb ht hn; omega)) (t ^ (n - t * (2 * t + 1) - 1)) := by
  refine ⟨fun d => mkConfig t n ht hn (decodeBase t ht (n - t * (2 * t + 1) - 1) d), ?_⟩
  intro d₁ d₂ heq
  exact decodeBase_injective t ht _ d₁ d₂ (mkConfig_injective t n ht hn heq)

/-- Sharpness of Ghora-Nayak's lower bound `p ≥ h*(h+1)/2` and combinatorial unboundedness
    of the period `n` for fixed even `h = 2*t` relevant poles (Conclusion Item 9). -/
theorem sharp_min_period_and_unbounded (t n : Nat) (ht : t ≥ 1) (hn : n ≥ t * (2 * t + 1)) :
    ∃ c : AdmissibleConfig n (by have := n_ge_three_of_lb ht hn; omega),
      (List.finRange n).countP c.pole = 2 * t := by
  refine ⟨mkConfig t n ht hn (fun _ => ⟨0, ht⟩), ?_⟩
  exact mkPole_count t n ht hn

/-- Helper: `(a + 1) ^ m > a ^ m` for `m ≥ 1`. -/
theorem pow_lt_succ_pow (a m : Nat) (hm : m ≥ 1) : a ^ m < (a + 1) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ j =>
      have hih := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have h1 : a ^ (j + 1) * a ≤ a ^ (j + 1) * (a + 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : a ^ (j + 1) * (a + 1) < (a + 1) ^ (j + 1) * (a + 1) :=
        Nat.mul_lt_mul_of_pos_right hih (by omega)
      exact Nat.lt_of_le_of_lt h1 h2

/-- Corollary (No Exponential Upper Bound):
    For every base `B : Nat`, there exists `N : Nat` such that for all `n ≥ N`,
    the number of admissible `n`-cycle configurations strictly exceeds `B ^ n`. -/
theorem super_exponential (B : Nat) :
    ∃ (N : Nat) (hN : N ≥ 1), ∀ n (hn : n ≥ N),
      CardGe (AdmissibleConfig n (Nat.le_trans hN hn)) (B ^ n + 1) := by
  let t := B * B + 1
  have ht : t ≥ 1 := by omega
  refine ⟨2 * t * (2 * t + 1) + 2, Nat.succ_le_succ (Nat.zero_le _), fun n hn => ?_⟩
  have hn1 : n ≥ t * (2 * t + 1) := by
    have : t * (2 * t + 1) ≤ 2 * t * (2 * t + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨g, hginj⟩ := lower_bound t n ht hn1
  let M := n - t * (2 * t + 1) - 1
  have h2M : n ≤ 2 * M := by
    have : 2 * (t * (2 * t + 1)) = 2 * t * (2 * t + 1) := (Nat.mul_assoc 2 t (2 * t + 1)).symm
    omega
  have hM1 : M ≥ 1 := by omega
  have hpow : B ^ n < t ^ M := by
    by_cases hB0 : B = 0
    · subst hB0
      have h0 : 0 ^ n = 0 := Nat.zero_pow (by omega)
      rw [h0]
      have : t = 1 := rfl
      rw [this, Nat.one_pow]
      exact Nat.zero_lt_one
    · have hB1 : 1 ≤ B := Nat.pos_of_ne_zero hB0
      have hle1 : B ^ n ≤ B ^ (2 * M) := Nat.pow_le_pow_right hB1 h2M
      have hsq : B ^ (2 * M) = (B * B) ^ M := by
        rw [Nat.pow_mul, Nat.pow_two]
      have hlt2 : (B * B) ^ M < (B * B + 1) ^ M := pow_lt_succ_pow (B * B) M hM1
      exact Nat.lt_of_le_of_lt (by rw [← hsq]; exact hle1) hlt2
  refine ⟨fun d => g ⟨d.val, Nat.lt_of_lt_of_le d.isLt hpow⟩, ?_⟩
  intro d₁ d₂ heq
  have hfin := hginj ⟨d₁.val, Nat.lt_of_lt_of_le d₁.isLt hpow⟩
    ⟨d₂.val, Nat.lt_of_lt_of_le d₂.isLt hpow⟩ heq
  exact Fin.ext (congrArg (Fin.val : Fin (t ^ M) → Nat) hfin)

end HermanRingConfigs
