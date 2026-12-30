module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.Trace.Basic

public section

namespace EvenCharPermPoly

section NatArithmetic

lemma pow_sub_one_dvd_pow_sub_one {a m t : ℕ} (ha : 1 ≤ a) :
    (a ^ m - 1) ∣ (a ^ (m * t) - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 1 ≤ a ^ (m * t) := Nat.one_le_pow _ _ ha
    have h2 : 1 ≤ a ^ m := Nat.one_le_pow _ _ ha
    have heq : a ^ (m * (t + 1)) - 1 = a ^ m * (a ^ (m * t) - 1) + (a ^ m - 1) := by
      have hmul : a ^ (m * (t + 1)) = a ^ m * a ^ (m * t) := by
        rw [Nat.mul_succ, pow_add, mul_comm]
      have hle : a ^ m ≤ a ^ m * a ^ (m * t) := Nat.le_mul_of_pos_right _ h1
      zify [Nat.one_le_pow _ _ ha, h1, h2, hle] at hmul ⊢
      linarith
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

lemma pow_add_one_dvd_pow_add_one_of_odd {a d t : ℕ} (ht : Odd t) :
    (a ^ d + 1) ∣ (a ^ (d * t) + 1) := by
  rcases ht with ⟨s, rfl⟩
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hd0 : d = 0
    · subst hd0; simp
    · simp [zero_pow hd0]
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  induction s with
  | zero => simp
  | succ s ih =>
    have h2d1 : 1 ≤ a ^ (2 * d) := Nat.one_le_pow _ _ ha1
    have h1 : a ^ (d * (2 * (s + 1) + 1)) = a ^ (2 * d) * a ^ (d * (2 * s + 1)) := by
      rw [← pow_add]; congr 1; ring
    have hle : a ^ (2 * d) - 1 ≤ a ^ (2 * d) * (a ^ (d * (2 * s + 1)) + 1) := by
      calc a ^ (2 * d) - 1 ≤ a ^ (2 * d) := Nat.sub_le _ _
        _ ≤ a ^ (2 * d) * (a ^ (d * (2 * s + 1)) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hstep : a ^ (d * (2 * (s + 1) + 1)) + 1 =
        a ^ (2 * d) * (a ^ (d * (2 * s + 1)) + 1) - (a ^ (2 * d) - 1) := by
      zify [h2d1, hle] at h1 ⊢
      linarith
    have hdvd2 : (a ^ d + 1) ∣ (a ^ (2 * d) - 1) := by
      have hd1 : 1 ≤ a ^ d := Nat.one_le_pow _ _ ha1
      have hsq : a ^ (2 * d) - 1 = (a ^ d + 1) * (a ^ d - 1) := by
        have h2 : a ^ (2 * d) = a ^ d * a ^ d := by rw [← pow_add]; congr 1; ring
        zify [hd1, h2d1] at h2 ⊢
        nlinarith
      exact ⟨a ^ d - 1, hsq⟩
    rw [hstep]
    exact Nat.dvd_sub (dvd_mul_of_dvd_right ih _) hdvd2

lemma pow_add_one_dvd_pow_sub_one_of_even {a d t : ℕ} (ha : 1 ≤ a) (ht : Even t) :
    (a ^ d + 1) ∣ (a ^ (d * t) - 1) := by
  rcases ht with ⟨s, rfl⟩
  have h1 : 1 ≤ a ^ d := Nat.one_le_pow _ _ ha
  have h2 : (a ^ (2 * d) - 1) ∣ (a ^ (d * (s + s)) - 1) := by
    have heq : d * (s + s) = (2 * d) * s := by ring
    rw [heq]
    exact pow_sub_one_dvd_pow_sub_one ha
  have hdvd : (a ^ d + 1) ∣ (a ^ (2 * d) - 1) := by
    have hsq : a ^ (2 * d) - 1 = (a ^ d + 1) * (a ^ d - 1) := by
      have hm : a ^ (2 * d) = a ^ d * a ^ d := by rw [← pow_add]; congr 1; ring
      zify [h1, Nat.one_le_pow _ _ ha] at hm ⊢
      nlinarith
    exact ⟨a ^ d - 1, hsq⟩
  exact dvd_trans hdvd h2

lemma zmod_pow_gcd_eq_one {g a m n : ℕ} (hm : (a : ZMod g) ^ m = 1) (hn : (a : ZMod g) ^ n = 1) :
    (a : ZMod g) ^ Nat.gcd m n = 1 := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simpa using hn
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    apply ih
    · have hdiv : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
      rw [hdiv, pow_add, pow_mul, hm, one_pow, one_mul] at hn
      exact hn
    · exact hm

lemma nat_gcd_pow_add_one_pow_sub_one {q k n : ℕ} (hq2 : 2 ≤ q) (hqe : Even q)
    (hk0 : 0 < k) (_hn0 : 0 < n) :
    Nat.gcd (q ^ k + 1) (q ^ n - 1) =
      if Even (n / Nat.gcd k n) then q ^ Nat.gcd k n + 1 else 1 := by
  set d := Nat.gcd k n
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left n hk0
  set a := k / d
  set b := n / d
  have hk_eq : d * a = k := Nat.mul_div_cancel' (Nat.gcd_dvd_left k n)
  have hn_eq : d * b = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right k n)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd0
  set g := Nat.gcd (q ^ k + 1) (q ^ n - 1)
  have hg_odd : Odd g := by
    have hqk_odd : Odd (q ^ k + 1) := by
      have hqk_ev : Even (q ^ k) := hqe.pow_of_ne_zero (Nat.ne_of_gt hk0)
      rcases hqk_ev with ⟨t, ht⟩; exact ⟨t, by omega⟩
    exact Odd.of_dvd_nat hqk_odd (Nat.gcd_dvd_left _ _)
  have hqk_mod : (q : ZMod g) ^ k = -1 := by
    have hdvd : g ∣ (q ^ k + 1) := Nat.gcd_dvd_left _ _
    have h0 : ((q ^ k + 1 : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hqn_mod : (q : ZMod g) ^ n = 1 := by
    have hdvd : g ∣ (q ^ n - 1) := Nat.gcd_dvd_right _ _
    have h1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
    have h0 : ((q ^ n - 1 : ℕ) : ZMod g) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hq2k_mod : (q : ZMod g) ^ (2 * k) = 1 := by
    rw [mul_comm, pow_mul, hqk_mod]; norm_num
  have hqgcd : (q : ZMod g) ^ Nat.gcd (2 * k) n = 1 :=
    zmod_pow_gcd_eq_one hq2k_mod hqn_mod
  by_cases hb : Even b
  · simp only [hb, ↓reduceIte]
    have ha_odd : Odd a := by
      by_contra ha_not
      have ha_ev : Even a := Nat.not_odd_iff_even.mp ha_not
      have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_ev
      have h2b : 2 ∣ b := even_iff_two_dvd.mp hb
      have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
      rw [hcop.gcd_eq_one] at h2g; omega
    have h1 : q ^ d + 1 ∣ g := by
      apply Nat.dvd_gcd
      · rw [← hk_eq]; exact pow_add_one_dvd_pow_add_one_of_odd ha_odd
      · rw [← hn_eq]; exact pow_add_one_dvd_pow_sub_one_of_even (by omega) hb
    have hgcd2 : Nat.gcd (2 * k) n = 2 * d := by
      have heq1 : 2 * k = d * (2 * a) := by rw [← hk_eq]; ring
      rw [heq1, ← hn_eq, Nat.gcd_mul_left]
      have hcop2 : Nat.gcd (2 * a) b = 2 := by
        rcases hb with ⟨b', hb'⟩
        have heq2 : b = 2 * b' := by omega
        rw [heq2, Nat.gcd_mul_left]
        have hcop' : Nat.Coprime a b' := by
          have : b' ∣ b := ⟨2, by omega⟩
          exact hcop.coprime_dvd_right this
        rw [hcop'.gcd_eq_one, mul_one]
      rw [hcop2]; ring
    rw [hgcd2] at hqgcd
    have hqd_mod : (q : ZMod g) ^ d = -1 := by
      rcases ha_odd with ⟨s, hs⟩
      have hsplit : k = (2 * d) * s + d := by rw [← hk_eq, hs]; ring
      rw [hsplit, pow_add, pow_mul, hqgcd, one_pow, one_mul] at hqk_mod
      exact hqk_mod
    have h2 : g ∣ (q ^ d + 1) := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [hqd_mod]; ring
    exact Nat.dvd_antisymm h2 h1
  · simp only [hb, ↓reduceIte]
    have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb
    have hgcd1 : Nat.gcd (2 * k) n = d := by
      have heq1 : 2 * k = d * (2 * a) := by rw [← hk_eq]; ring
      rw [heq1, ← hn_eq, Nat.gcd_mul_left]
      have hcop2b : Nat.Coprime 2 b := Nat.coprime_two_left.mpr hb_odd
      rw [(hcop2b.mul_left hcop).gcd_eq_one, mul_one]
    rw [hgcd1] at hqgcd
    have hqk_one : (q : ZMod g) ^ k = 1 := by
      rw [← hk_eq, pow_mul, hqgcd, one_pow]
    have htwo : ((2 : ℕ) : ZMod g) = 0 := by
      have h11 : (1 : ZMod g) + (1 : ZMod g) = 0 := by
        have hneg : (1 : ZMod g) = -1 := hqk_one.symm.trans hqk_mod
        calc (1 : ZMod g) + 1 = 1 + -1 := by nth_rw 2 [hneg]
          _ = 0 := add_neg_cancel _
      have h2eq : ((2 : ℕ) : ZMod g) = (1 : ZMod g) + 1 := by norm_num
      rw [h2eq]; exact h11
    have hg2 : g ∣ 2 := (ZMod.natCast_eq_zero_iff 2 g).mp htwo
    rcases hg_odd with ⟨t, ht⟩
    have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
    omega

end NatArithmetic

section CharTwoBasics

variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]

lemma charP_two_K (F : Type) [Field F] [CharP F 2] (K : Type) [Field K] [Algebra F K] :
    CharP K 2 :=
  charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F K) 2

lemma add_self_K (F : Type) [Field F] [CharP F 2] {K : Type} [Field K] [Algebra F K] (x : K) :
    x + x = 0 := by
  have : CharP K 2 := charP_two_K F K
  exact CharTwo.add_self_eq_zero x

lemma neg_eq_self_K (F : Type) [Field F] [CharP F 2] {K : Type} [Field K] [Algebra F K] (x : K) :
    -x = x := by
  have : CharP K 2 := charP_two_K F K
  exact CharTwo.neg_eq x

lemma sub_eq_add_K (F : Type) [Field F] [CharP F 2] {K : Type} [Field K] [Algebra F K] (x y : K) :
    x - y = x + y := by
  have : CharP K 2 := charP_two_K F K
  exact CharTwo.sub_eq_add x y

lemma add_eq_zero_iff_eq_K (F : Type) [Field F] [CharP F 2] {K : Type} [Field K] [Algebra F K]
    (x y : K) : x + y = 0 ↔ x = y := by
  have : CharP K 2 := charP_two_K F K
  exact CharTwo.add_eq_zero

lemma two_eq_zero_K (F : Type) [Field F] [CharP F 2] (K : Type) [Field K] [Algebra F K] :
    (2 : K) = 0 := by
  have : CharP K 2 := charP_two_K F K
  exact CharTwo.two_eq_zero

lemma nsmul_eq_ite_K (F : Type) [Field F] [CharP F 2] {K : Type} [Field K] [Algebra F K]
    (m : ℕ) (x : K) : m • x = if Even m then 0 else x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul, ih]
    by_cases h : Even m
    · have h' : ¬ Even (m + 1) := by
        rcases h with ⟨t, rfl⟩; intro ⟨s, hs⟩; omega
      simp [h, h']
    · have h' : Even (m + 1) := by
        have ho : Odd m := Nat.not_even_iff_odd.mp h
        rcases ho with ⟨t, rfl⟩; exact ⟨t + 1, by omega⟩
      simp [h, h', add_self_K F]

lemma card_F_eq_two_pow : Fintype.card F = 2 ^ Nat.log 2 (Fintype.card F) := by
  obtain ⟨r, -, hr⟩ := FiniteField.card F 2
  have hlog : Nat.log 2 (Fintype.card F) = (r : ℕ) := by
    rw [hr, Nat.log_pow (by decide : 1 < 2)]
  rw [hlog, hr]

lemma card_F_even : Even (Fintype.card F) := by
  obtain ⟨r, -, hr⟩ := FiniteField.card F 2
  rw [hr]
  have hr1 : 1 ≤ (r : ℕ) := r.pos
  obtain ⟨r', hr'⟩ : ∃ r', (r : ℕ) = r' + 1 := ⟨(r : ℕ) - 1, by omega⟩
  rw [hr']
  exact ⟨2 ^ r', by ring⟩

omit [CharP F 2] in
lemma one_lt_card_F : 1 < Fintype.card F := Fintype.one_lt_card

omit [CharP F 2] in
lemma card_F_pos : 0 < Fintype.card F := Fintype.card_pos

omit [Fintype F] [CharP F 2] in
lemma finrank_pos_FK : 0 < Module.finrank F K := Module.finrank_pos

omit [CharP F 2] in
lemma card_K_eq_pow : Fintype.card K = Fintype.card F ^ Module.finrank F K := by
  have h := Module.card_eq_pow_finrank (K := F) (V := K)
  simpa only [Nat.card_eq_fintype_card] using h

omit [CharP F 2] in
lemma pow_card_F_eq_self (c : F) : c ^ Fintype.card F = c :=
  FiniteField.pow_card c

omit [CharP F 2] in
lemma pow_card_K_eq_self (x : K) : x ^ (Fintype.card F ^ Module.finrank F K) = x := by
  rw [← card_K_eq_pow (F := F) (K := K)]
  exact FiniteField.pow_card x

omit [Fintype K] in
lemma pow_q_add (i : ℕ) (x y : K) :
    (x + y) ^ (Fintype.card F ^ i) = x ^ (Fintype.card F ^ i) + y ^ (Fintype.card F ^ i) := by
  have : CharP K 2 := charP_two_K F K
  have : ExpChar K 2 := ExpChar.prime (by decide : Nat.Prime 2)
  have hq : Fintype.card F ^ i = 2 ^ (Nat.log 2 (Fintype.card F) * i) := by
    conv_lhs => rw [card_F_eq_two_pow (F := F)]
    rw [← pow_mul]
  rw [hq]
  exact add_pow_expChar_pow x y 2 (Nat.log 2 (Fintype.card F) * i)

omit [Fintype K] in
lemma pow_q_sum {ι : Type*} (s : Finset ι) (f : ι → K) (i : ℕ) :
    (∑ a ∈ s, f a) ^ (Fintype.card F ^ i) = ∑ a ∈ s, (f a) ^ (Fintype.card F ^ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero i (Fintype.card_ne_zero))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pow_q_add (F := F), ih, Finset.sum_insert ha]

omit [CharP F 2] [Fintype K] in
lemma pow_q_algebraMap (i : ℕ) (c : F) :
    (algebraMap F K c) ^ (Fintype.card F ^ i) = algebraMap F K c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← map_pow, pow_card_F_eq_self]

omit [CharP F 2] [Fintype K] in
lemma pow_q_smul (i : ℕ) (c : F) (x : K) :
    (c • x) ^ (Fintype.card F ^ i) = c • x ^ (Fintype.card F ^ i) := by
  rw [Algebra.smul_def, mul_pow, pow_q_algebraMap, ← Algebra.smul_def]

omit [Fintype K] in
lemma pow_q_injective (i : ℕ) : Function.Injective (fun x : K => x ^ (Fintype.card F ^ i)) := by
  intro x y hxy
  dsimp only at hxy
  have h0 : (x + y) ^ (Fintype.card F ^ i) = 0 := by
    rw [pow_q_add (F := F), hxy, add_self_K F]
  have hxy0 : x + y = 0 := by by_contra hne; exact pow_ne_zero _ hne h0
  exact (add_eq_zero_iff_eq_K F x y).mp hxy0

lemma pow_q_bijective (i : ℕ) : Function.Bijective (fun x : K => x ^ (Fintype.card F ^ i)) :=
  (Finite.injective_iff_bijective).mp (pow_q_injective (F := F) i)

lemma pow_two_bijective (F : Type) [Field F] [Fintype F] [CharP F 2] {K : Type} [Field K]
    [Fintype K] [Algebra F K] : Function.Bijective (fun x : K => x ^ 2) := by
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  dsimp only at hxy
  have h0 : (x + y) ^ 2 = 0 := by
    rw [add_sq, two_mul, add_self_K F, zero_mul, add_zero, hxy, add_self_K F]
  have hxy0 : x + y = 0 := by by_contra hne; exact pow_ne_zero _ hne h0
  exact (add_eq_zero_iff_eq_K F x y).mp hxy0

omit [CharP F 2] in
lemma pow_q_mul_finrank (m : ℕ) (x : K) :
    x ^ (Fintype.card F ^ (Module.finrank F K * m)) = x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, pow_card_K_eq_self]

omit [CharP F 2] in
lemma pow_q_mod_eq (x : K) (a b : ℕ) (h : a % Module.finrank F K = b % Module.finrank F K) :
    x ^ (Fintype.card F ^ a) = x ^ (Fintype.card F ^ b) := by
  set n := Module.finrank F K
  have hred : ∀ t : ℕ, x ^ (Fintype.card F ^ t) = x ^ (Fintype.card F ^ (t % n)) := by
    intro t
    have hdiv : t = n * (t / n) + t % n := (Nat.div_add_mod t n).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, pow_q_mul_finrank (F := F)]
  rw [hred a, hred b, h]

/-! ### Intermediate subfields `F_{q^m} = {x : K | x^(q^m) = x}` -/

@[expose] def subF (F K : Type) [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K]
    [Algebra F K] (m : ℕ) : Submodule F K where
  carrier := {x : K | x ^ (Fintype.card F ^ m) = x}
  add_mem' {x y} hx hy := by
    show (x + y) ^ (Fintype.card F ^ m) = x + y
    rw [pow_q_add (F := F), hx, hy]
  zero_mem' := zero_pow (pow_ne_zero m Fintype.card_ne_zero)
  smul_mem' c x hx := by
    show (c • x) ^ (Fintype.card F ^ m) = c • x
    rw [pow_q_smul (F := F), hx]

@[simp] lemma mem_subF {m : ℕ} {x : K} :
    x ∈ subF F K m ↔ x ^ (Fintype.card F ^ m) = x := Iff.rfl

lemma subF_one_mem (m : ℕ) : (1 : K) ∈ subF F K m := one_pow _

lemma subF_mul_mem {m : ℕ} {x y : K} (hx : x ∈ subF F K m) (hy : y ∈ subF F K m) :
    x * y ∈ subF F K m := by
  rw [mem_subF, mul_pow, hx, hy]

lemma subF_inv_mem {m : ℕ} {x : K} (hx : x ∈ subF F K m) : x⁻¹ ∈ subF F K m := by
  rw [mem_subF, inv_pow, hx]

lemma subF_pow_mem {m : ℕ} {x : K} (hx : x ∈ subF F K m) (t : ℕ) : x ^ t ∈ subF F K m := by
  rw [mem_subF, ← pow_mul, mul_comm, pow_mul, hx]

lemma subF_le_of_dvd {m₁ m₂ : ℕ} (h : m₁ ∣ m₂) : subF F K m₁ ≤ subF F K m₂ := by
  rcases h with ⟨t, rfl⟩
  intro x hx
  rw [mem_subF] at hx ⊢
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, hx]

lemma subF_finrank_eq_top : subF F K (Module.finrank F K) = ⊤ := by
  ext x
  simp only [mem_subF, Submodule.mem_top, iff_true]
  exact pow_card_K_eq_self (F := F) x

lemma subF_inf_eq_gcd (m₁ m₂ : ℕ) :
    subF F K m₁ ⊓ subF F K m₂ = subF F K (Nat.gcd m₁ m₂) := by
  apply le_antisymm
  · intro x hx
    have h1 : x ^ (Fintype.card F ^ m₁) = x := hx.1
    have h2 : x ^ (Fintype.card F ^ m₂) = x := hx.2
    rw [mem_subF]
    have key : ∀ a b : ℕ, x ^ (Fintype.card F ^ a) = x → x ^ (Fintype.card F ^ b) = x →
        x ^ (Fintype.card F ^ Nat.gcd a b) = x := by
      intro a b
      induction a, b using Nat.gcd.induction with
      | H0 b => intro _ hb; simpa using hb
      | H1 a b _ ih =>
        intro ha' hb'
        rw [Nat.gcd_rec]
        apply ih
        · have hsub : ∀ k : ℕ, x ^ (Fintype.card F ^ (b % a + a * k)) = x →
              x ^ (Fintype.card F ^ (b % a)) = x := by
            intro k
            induction k with
            | zero => simp
            | succ k ihk =>
              intro hk
              apply ihk
              apply pow_q_injective (F := F) a
              dsimp only
              rw [← pow_mul, ← pow_add]
              have heq : b % a + a * k + a = b % a + a * (k + 1) := by ring
              rw [heq, hk, ha']
          apply hsub (b / a)
          rwa [add_comm, Nat.div_add_mod]
        · exact ha'
    exact key m₁ m₂ h1 h2
  · exact le_inf (subF_le_of_dvd (Nat.gcd_dvd_left m₁ m₂))
      (subF_le_of_dvd (Nat.gcd_dvd_right m₁ m₂))

lemma card_subF_le {m : ℕ} (hm0 : 0 < m) :
    Nat.card (subF F K m) ≤ Fintype.card F ^ m := by
  classical
  set qm := Fintype.card F ^ m
  have h1 : 1 < qm := one_lt_pow₀ (one_lt_card_F (F := F)) (Nat.ne_of_gt hm0)
  have hpoly_ne : (Polynomial.X ^ qm - Polynomial.X : Polynomial K) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff qm) h0
    have hne : (1 : ℕ) ≠ qm := Nat.ne_of_lt h1
    simp [Polynomial.coeff_X, hne] at hcoeff
  have hdeg : (Polynomial.X ^ qm - Polynomial.X : Polynomial K).natDegree ≤ qm :=
    le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp; omega))
  have hsub_roots : (Finset.univ.filter fun y : K => y ^ qm = y) ⊆
      (Polynomial.X ^ qm - Polynomial.X : Polynomial K).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hy]
  have hcard_eq : Nat.card (subF F K m) = (Finset.univ.filter fun y : K => y ^ qm = y).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter fun y : K => y ^ qm = y)]
    intro x; simp [qm]
  rw [hcard_eq]
  exact le_trans (Finset.card_le_card hsub_roots)
    (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hdeg))

lemma mem_subF_one_iff (x : K) : x ∈ subF F K 1 ↔ ∃ c : F, algebraMap F K c = x := by
  classical
  set q := Fintype.card F
  have hsub : (Finset.univ.image (algebraMap F K)) ⊆
      (Finset.univ.filter fun y : K => y ^ q = y) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa only [pow_one] using pow_q_algebraMap (F := F) (K := K) 1 c
  have hle : (Finset.univ.filter fun y : K => y ^ q = y).card ≤ q := by
    have h := card_subF_le (F := F) (K := K) (m := 1) (by decide)
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.filter fun y : K => y ^ q = y)] at h
    · simpa [q] using h
    · intro y; simp [q]
  have hcard_img : (Finset.univ.image (algebraMap F K)).card = q := by
    rw [Finset.card_image_of_injective _ (FaithfulSMul.algebraMap_injective F K), Finset.card_univ]
  have heq : Finset.univ.image (algebraMap F K) = Finset.univ.filter fun y : K => y ^ q = y :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  constructor
  · intro hx
    have hx' : x ∈ Finset.univ.filter fun y : K => y ^ q = y := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mem_subF, pow_one] at hx
      exact hx
    rw [← heq] at hx'
    rcases Finset.mem_image.mp hx' with ⟨c, _, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    rw [mem_subF, pow_one]
    simpa only [pow_one] using pow_q_algebraMap (F := F) (K := K) 1 c

lemma card_subF_eq_of_dvd {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) :
    Nat.card (subF F K m) = Fintype.card F ^ m := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  have hle := card_subF_le (F := F) (K := K) hm0
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = q ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      card_K_eq_pow (F := F)]
  rcases hmn with ⟨t, ht⟩
  have hdvd : (q ^ m - 1) ∣ (q ^ n - 1) := by
    rw [ht]; exact pow_sub_one_dvd_pow_sub_one (le_of_lt (one_lt_card_F (F := F)))
  have hqm1_pos : 0 < q ^ m - 1 := by
    have : 1 < q ^ m := one_lt_pow₀ (one_lt_card_F (F := F)) (Nat.ne_of_gt hm0)
    omega
  set r := (q ^ n - 1) / (q ^ m - 1)
  have hr_mul : (q ^ m - 1) * r = q ^ n - 1 := Nat.mul_div_cancel' hdvd
  set h : Kˣ := g ^ r
  have hord_h : orderOf h = q ^ m - 1 := by
    rw [orderOf_pow, hord_g, ← hr_mul]
    have hgcd : Nat.gcd ((q ^ m - 1) * r) r = r := by
      rw [Nat.gcd_comm]; exact Nat.gcd_eq_left ⟨q ^ m - 1, by ring⟩
    rw [hgcd, Nat.mul_div_cancel _ (by
      have hqn : 0 < q ^ n - 1 := by
        have : 1 < q ^ n := one_lt_pow₀ (one_lt_card_F (F := F)) (Nat.ne_of_gt (finrank_pos_FK (F := F) (K := K)))
        omega
      by_contra hr0; push Not at hr0
      have : r = 0 := Nat.le_zero.mp hr0
      rw [this, mul_zero] at hr_mul; omega)]
  have h_mem : ∀ j : ℕ, ((h ^ j : Kˣ) : K) ∈ subF F K m := by
    intro j
    rw [mem_subF]
    have hpow1 : (h ^ j) ^ (q ^ m - 1) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, ← hord_h, pow_orderOf_eq_one, one_pow]
    have hval1 : (((h ^ j : Kˣ) : K)) ^ (q ^ m - 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, hpow1, Units.val_one]
    have hqm_eq : Fintype.card F ^ m = (q ^ m - 1) + 1 := by change q ^ m = (q ^ m - 1) + 1; omega
    rw [hqm_eq, pow_succ, hval1, one_mul]
  let f : Option (Fin (q ^ m - 1)) → subF F K m := fun opt =>
    match opt with
    | none => 0
    | some j => ⟨((h ^ j.1 : Kˣ) : K), h_mem j.1⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j =>
        have h0 : ((h ^ j.1 : Kˣ) : K) = 0 := (congrArg Subtype.val hab).symm
        exact ((h ^ j.1).ne_zero h0).elim
    | some i =>
      cases b with
      | none =>
        have h0 : ((h ^ i.1 : Kˣ) : K) = 0 := congrArg Subtype.val hab
        exact ((h ^ i.1).ne_zero h0).elim
      | some j =>
        have hu : h ^ i.1 = h ^ j.1 := Units.ext (congrArg Subtype.val hab)
        congr 1; apply Fin.ext
        exact (pow_injOn_Iio_orderOf (x := h)) (by rw [hord_h]; exact i.2) (by rw [hord_h]; exact j.2) hu
  have hge : q ^ m ≤ Nat.card (subF F K m) := by
    have hcard_opt : Fintype.card (Option (Fin (q ^ m - 1))) = q ^ m := by
      simp [Fintype.card_option, Fintype.card_fin]; omega
    rw [Nat.card_eq_fintype_card, ← hcard_opt]
    exact Fintype.card_le_of_injective f hf_inj
  exact le_antisymm hle hge

lemma finrank_subF_of_dvd {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) :
    Module.finrank F (subF F K m) = m := by
  classical
  have h1 : Nat.card (subF F K m) = Fintype.card F ^ Module.finrank F (subF F K m) := by
    simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := subF F K m)
  have h2 : Nat.card (subF F K m) = Fintype.card F ^ m := card_subF_eq_of_dvd hm0 hmn
  exact Nat.pow_right_injective (one_lt_card_F (F := F)) (h1.symm.trans h2)

lemma dvd_finrank_of_card_subF {m : ℕ} (hm0 : 0 < m)
    (hcard : Nat.card (subF F K m) = Fintype.card F ^ m) :
    m ∣ Module.finrank F K := by
  set n := Module.finrank F K
  have hinf : subF F K m = subF F K (Nat.gcd m n) := by
    rw [← subF_inf_eq_gcd, subF_finrank_eq_top, inf_top_eq]
  have hd0 : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm0
  have hcard_g : Nat.card (subF F K (Nat.gcd m n)) = Fintype.card F ^ Nat.gcd m n :=
    card_subF_eq_of_dvd hd0 (Nat.gcd_dvd_right m n)
  rw [hinf] at hcard
  have heq : m = Nat.gcd m n :=
    Nat.pow_right_injective (one_lt_card_F (F := F)) (hcard.symm.trans hcard_g)
  rw [heq]; exact Nat.gcd_dvd_right m n

/-! ### Relative traces `relTr` and `trSum` -/

@[expose] def relTr (F K : Type) [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K]
    [Algebra F K] (r m : ℕ) : K →ₗ[F] K where
  toFun x := ∑ i ∈ Finset.range (r / m), x ^ (Fintype.card F ^ (m * i))
  map_add' x y := by
    simp only [pow_q_add (F := F), Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [pow_q_smul (F := F), RingHom.id_apply, Finset.smul_sum]

@[expose] noncomputable def trSum (F K : Type) [Field F] [Fintype F] [CharP F 2]
    [Field K] [Fintype K] [Algebra F K] (m : ℕ) : K →ₗ[F] K :=
  relTr F K (Module.finrank F K) m

lemma trSum_apply (m : ℕ) (x : K) :
    trSum F K m x = ∑ i ∈ Finset.range (Module.finrank F K / m), x ^ (Fintype.card F ^ (m * i)) :=
  rfl

lemma trSum_one_apply (x : K) :
    trSum F K 1 x = ∑ i ∈ Finset.range (Module.finrank F K), x ^ (Fintype.card F ^ i) := by
  simp [trSum, relTr]

lemma trSum_one_eq_algebraMap_trace (x : K) :
    trSum F K 1 x = algebraMap F K (Algebra.trace F K x) := by
  rw [trSum_one_apply, FiniteField.algebraMap_trace_eq_sum_pow]
  simp only [Nat.card_eq_fintype_card]

lemma trSum_nondegenerate {a : K} (ha : ∀ b : K, trSum F K 1 (a * b) = 0) : a = 0 := by
  have htr := (traceForm_nondegenerate F K).1 a
  apply htr
  intro b
  rw [Algebra.traceForm_apply]
  apply FaithfulSMul.algebraMap_injective F K
  rw [map_zero, ← trSum_one_eq_algebraMap_trace]
  exact ha b

lemma trSum_pow_q_mul {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) (x : K) :
    trSum F K m (x ^ (Fintype.card F ^ m)) = trSum F K m x := by
  set n := Module.finrank F K
  set t := n / m
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd (finrank_pos_FK (F := F) (K := K)) hmn) hm0
  have htm : m * t = n := Nat.mul_div_cancel' hmn
  change (∑ i ∈ Finset.range t, (x ^ (Fintype.card F ^ m)) ^ (Fintype.card F ^ (m * i))) =
    ∑ i ∈ Finset.range t, x ^ (Fintype.card F ^ (m * i))
  have hpow : ∀ i : ℕ, (x ^ (Fintype.card F ^ m)) ^ (Fintype.card F ^ (m * i)) =
      x ^ (Fintype.card F ^ (m * (i + 1))) := by
    intro i
    rw [← pow_mul, ← pow_add]; congr 2; ring
  simp_rw [hpow]
  obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [ht', Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, pow_one]
  rw [← ht', htm, pow_card_K_eq_self (F := F), add_comm]

lemma trSum_mem_subF {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) (x : K) :
    trSum F K m x ∈ subF F K m := by
  rw [mem_subF]
  calc (trSum F K m x) ^ (Fintype.card F ^ m)
      = (∑ i ∈ Finset.range (Module.finrank F K / m), x ^ (Fintype.card F ^ (m * i))) ^
          (Fintype.card F ^ m) := rfl
    _ = ∑ i ∈ Finset.range (Module.finrank F K / m),
          (x ^ (Fintype.card F ^ (m * i))) ^ (Fintype.card F ^ m) :=
        pow_q_sum (F := F) _ _ m
    _ = ∑ i ∈ Finset.range (Module.finrank F K / m),
          (x ^ (Fintype.card F ^ m)) ^ (Fintype.card F ^ (m * i)) := by
        apply Finset.sum_congr rfl; intro i _
        rw [← pow_mul, mul_comm, pow_mul]
    _ = trSum F K m (x ^ (Fintype.card F ^ m)) := rfl
    _ = trSum F K m x := trSum_pow_q_mul hm0 hmn x

lemma trSum_one_pow_q (x : K) : trSum F K 1 (x ^ Fintype.card F) = trSum F K 1 x := by
  simpa only [pow_one] using trSum_pow_q_mul (F := F) (K := K) (m := 1) (by decide) (one_dvd _) x

lemma pow_q_mul_of_mem_subF {m : ℕ} {c : K} (hc : c ∈ subF F K m) (i : ℕ) :
    c ^ (Fintype.card F ^ (m * i)) = c := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih]
    exact hc

lemma trSum_mul_left_of_mem_subF {m : ℕ} {c : K} (hc : c ∈ subF F K m) (x : K) :
    trSum F K m (c * x) = c * trSum F K m x := by
  simp only [trSum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_pow, pow_q_mul_of_mem_subF hc i]

lemma relTr_trSum {m r : ℕ} (hm0 : 0 < m) (hmr : m ∣ r) (hrn : r ∣ Module.finrank F K) (x : K) :
    relTr F K r m (trSum F K r x) = trSum F K m x := by
  set n := Module.finrank F K
  have hr0 : 0 < r := by
    rcases hrn with ⟨u, hu⟩
    have hn0 : 0 < n := finrank_pos_FK (F := F) (K := K)
    by_contra h; push Not at h
    have : r = 0 := Nat.le_zero.mp h
    rw [this, zero_mul] at hu; omega
  set a := r / m
  set b := n / r
  have ha : m * a = r := Nat.mul_div_cancel' hmr
  have hb : r * b = n := Nat.mul_div_cancel' hrn
  have hab : n / m = a * b := by
    have : n = m * (a * b) := by rw [← hb, ← ha]; ring
    rw [this, Nat.mul_div_cancel_left _ hm0]
  simp only [relTr, trSum, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ j ∈ Finset.range a,
      (∑ i ∈ Finset.range b, x ^ (Fintype.card F ^ (r * i))) ^ (Fintype.card F ^ (m * j)) =
      ∑ i ∈ Finset.range b, x ^ (Fintype.card F ^ (m * (a * i + j))) := by
    intro j _
    rw [pow_q_sum (F := F)]
    apply Finset.sum_congr rfl; intro i _
    rw [← pow_mul, ← pow_add]
    congr 2
    rw [← ha]; ring
  rw [Finset.sum_congr rfl h1, hab, Finset.sum_comm, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun t _ => (t / a, t % a)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_range] at ht
    have ha0 : 0 < a := Nat.div_pos (Nat.le_of_dvd hr0 hmr) hm0
    have hlt' : t < b * a := by rwa [mul_comm]
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hlt')),
      Finset.mem_range.mpr (Nat.mod_lt t ha0)⟩
  · intro t₁ _ t₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [← Nat.div_add_mod t₁ a, ← Nat.div_add_mod t₂ a, h1, h2]
  · intro ⟨i, j⟩ hij
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    refine ⟨a * i + j, Finset.mem_range.mpr ?_, ?_⟩
    · have : a * i + j < a * (i + 1) := by rw [Nat.mul_succ]; omega
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left a (Nat.succ_le_of_lt hi))
    · have ha0 : 0 < a := Nat.div_pos (Nat.le_of_dvd hr0 hmr) hm0
      exact Prod.ext
        (by rw [Nat.mul_add_div ha0, Nat.div_eq_of_lt hj, add_zero])
        (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj])
  · intro t _
    congr 2
    rw [Nat.div_add_mod]

lemma trSum_of_mem_subF {m : ℕ} {x : K} (hx : x ∈ subF F K m) :
    trSum F K m x = if Even (Module.finrank F K / m) then 0 else x := by
  simp only [trSum_apply]
  have hterm : ∀ i ∈ Finset.range (Module.finrank F K / m), x ^ (Fintype.card F ^ (m * i)) = x :=
    fun i _ => pow_q_mul_of_mem_subF hx i
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range]
  exact nsmul_eq_ite_K F _ x

lemma trSum_eq_relTr_of_mem_subF_of_odd {m r : ℕ} (hm0 : 0 < m) (hmr : m ∣ r)
    (hrn : r ∣ Module.finrank F K) (hodd : Odd (Module.finrank F K / r))
    {x : K} (hx : x ∈ subF F K r) :
    trSum F K m x = relTr F K r m x := by
  rw [← relTr_trSum hm0 hmr hrn x, trSum_of_mem_subF hx]
  have hne : ¬ Even (Module.finrank F K / r) := Nat.not_even_iff_odd.mpr hodd
  simp [hne]

lemma range_trSum {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) :
    LinearMap.range (trSum F K m) = subF F K m := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact trSum_mem_subF hm0 hmn x
  · set q := Fintype.card F
    set n := Module.finrank F K
    set t := n / m
    have ht0 : 0 < t := Nat.div_pos (Nat.le_of_dvd (finrank_pos_FK (F := F) (K := K)) hmn) hm0
    have htm : m * t = n := Nat.mul_div_cancel' hmn
    have hex_nz : ∃ x₀ : K, trSum F K m x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      let P : Polynomial K := ∑ i ∈ Finset.range t, Polynomial.X ^ (q ^ (m * i))
      have hP_ne : P ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun p : Polynomial K => p.coeff 1) h0
        rw [Polynomial.coeff_zero] at hcoeff
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hcoeff
        have hsum1 : (∑ i ∈ Finset.range t, if 1 = q ^ (m * i) then (1 : K) else 0) = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi
            have hlt : 1 < q ^ (m * i) :=
              one_lt_pow₀ (one_lt_card_F (F := F)) (mul_ne_zero (Nat.ne_of_gt hm0) hi)
            simp [Nat.ne_of_lt hlt]
          · intro hni; exact (hni (Finset.mem_range.mpr ht0)).elim
        rw [hsum1] at hcoeff
        exact one_ne_zero hcoeff
      have hdeg_le : P.natDegree ≤ q ^ (n - 1) := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Polynomial.natDegree_X_pow]
        have hmi : m * i ≤ n - 1 := by
          have : m * i < m * t := Nat.mul_lt_mul_of_pos_left hi hm0
          rw [htm] at this; omega
        exact Nat.pow_le_pow_right (card_F_pos (F := F)) hmi
      have hdeg : P.natDegree < q ^ n := by
        have hn1 : n - 1 < n := Nat.sub_lt (finrank_pos_FK (F := F) (K := K)) (by decide)
        exact lt_of_le_of_lt hdeg_le (Nat.pow_lt_pow_right (one_lt_card_F (F := F)) hn1)
      have hcard_K : Fintype.card K ≤ P.natDegree := by
        have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := by
          intro x _
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
          simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
          exact hall x
        calc Fintype.card K = (Finset.univ : Finset K).card := rfl
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' _
      have hcard_eq : Fintype.card K = q ^ n := card_K_eq_pow (F := F)
      omega
    obtain ⟨x₀, hx₀⟩ := hex_nz
    intro z hz
    have hy₀ : trSum F K m x₀ ∈ subF F K m := trSum_mem_subF hm0 hmn x₀
    have hc : z * (trSum F K m x₀)⁻¹ ∈ subF F K m := subF_mul_mem hz (subF_inv_mem hy₀)
    refine ⟨z * (trSum F K m x₀)⁻¹ * x₀, ?_⟩
    rw [trSum_mul_left_of_mem_subF hc, mul_assoc, inv_mul_cancel₀ hx₀, mul_one]

lemma finrank_ker_trSum {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) :
    Module.finrank F (LinearMap.ker (trSum F K m)) + m = Module.finrank F K := by
  have h := LinearMap.finrank_range_add_finrank_ker (trSum F K m)
  rw [range_trSum hm0 hmn, finrank_subF_of_dvd hm0 hmn] at h
  omega

/-! ### Additive Hilbert 90: `x ↦ x + x^(q^k)` -/

@[expose] def artinMap (F K : Type) [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K]
    [Algebra F K] (k : ℕ) : K →ₗ[F] K where
  toFun x := x + x ^ (Fintype.card F ^ k)
  map_add' x y := by rw [pow_q_add (F := F)]; ring
  map_smul' c x := by rw [pow_q_smul (F := F)]; simp [smul_add]

lemma ker_artinMap (k : ℕ) :
    LinearMap.ker (artinMap F K k) = subF F K (Nat.gcd k (Module.finrank F K)) := by
  rw [← subF_inf_eq_gcd, subF_finrank_eq_top, inf_top_eq]
  ext x
  simp only [LinearMap.mem_ker, artinMap, LinearMap.coe_mk, AddHom.coe_mk, mem_subF,
    add_eq_zero_iff_eq_K F, eq_comm]

lemma range_artinMap {k : ℕ} (hk0 : 0 < k) :
    LinearMap.range (artinMap F K k) =
      LinearMap.ker (trSum F K (Nat.gcd k (Module.finrank F K))) := by
  set d := Nat.gcd k (Module.finrank F K)
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hk0
  have hdn : d ∣ Module.finrank F K := Nat.gcd_dvd_right _ _
  have hle : LinearMap.range (artinMap F K k) ≤ LinearMap.ker (trSum F K d) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change trSum F K d (x + x ^ (Fintype.card F ^ k)) = 0
    rw [map_add]
    have hdk : d ∣ k := Nat.gcd_dvd_left _ _
    rcases hdk with ⟨t, ht⟩
    have hpow_tr : ∀ s : ℕ, trSum F K d (x ^ (Fintype.card F ^ (d * s))) = trSum F K d x := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        have h1 : x ^ (Fintype.card F ^ (d * (s + 1))) =
            (x ^ (Fintype.card F ^ (d * s))) ^ (Fintype.card F ^ d) := by
          rw [← pow_mul, ← pow_add, ← Nat.mul_succ]
        rw [h1, trSum_pow_q_mul hd0 hdn, ih]
    rw [ht, hpow_tr t, add_self_K F]
  have hdim_eq : Module.finrank F (LinearMap.range (artinMap F K k)) =
      Module.finrank F (LinearMap.ker (trSum F K d)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (artinMap F K k)
    rw [ker_artinMap, finrank_subF_of_dvd hd0 hdn] at h1
    have h2 := finrank_ker_trSum (F := F) (K := K) hd0 hdn
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim_eq

/-! ### Trace orthogonality and adjoints -/

@[expose] def orth (F K : Type) [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K]
    [Algebra F K] (U : Submodule F K) : Submodule F K where
  carrier := {v : K | ∀ u ∈ U, trSum F K 1 (u * v) = 0}
  add_mem' {v₁ v₂} h1 h2 u hu := by
    show trSum F K 1 (u * (v₁ + v₂)) = 0
    rw [mul_add, map_add, h1 u hu, h2 u hu, add_zero]
  zero_mem' u _ := by show trSum F K 1 (u * 0) = 0; simp
  smul_mem' c v hv u hu := by
    show trSum F K 1 (u * (c • v)) = 0
    rw [mul_smul_comm, map_smul, hv u hu, smul_zero]

@[simp] lemma mem_orth {U : Submodule F K} {v : K} :
    v ∈ orth F K U ↔ ∀ u ∈ U, trSum F K 1 (u * v) = 0 := Iff.rfl

@[expose] noncomputable def traceToDualLin (F K : Type) [Field F] [Fintype F] [CharP F 2]
    [Field K] [Fintype K] [Algebra F K] : K →ₗ[F] Module.Dual F K where
  toFun v :=
    { toFun := fun u => Algebra.trace F K (u * v)
      map_add' := fun u₁ u₂ => by rw [add_mul, map_add]
      map_smul' := fun c u => by rw [smul_mul_assoc, map_smul, RingHom.id_apply] }
  map_add' v₁ v₂ := by ext u; simp [mul_add, map_add]
  map_smul' c v := by ext u; simp [map_smul]

lemma traceToDualLin_bijective : Function.Bijective (traceToDualLin F K) := by
  have hinj : Function.Injective (traceToDualLin F K) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply trSum_nondegenerate (F := F)
    intro u
    rw [mul_comm, trSum_one_eq_algebraMap_trace]
    have h0 := congrArg (fun f : Module.Dual F K => f u) hv
    dsimp only [traceToDualLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at h0
    rw [h0, map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq).symm).mp hinj⟩

@[expose] noncomputable def traceToDual (F K : Type) [Field F] [Fintype F] [CharP F 2]
    [Field K] [Fintype K] [Algebra F K] : K ≃ₗ[F] Module.Dual F K :=
  LinearEquiv.ofBijective (traceToDualLin F K) (traceToDualLin_bijective (F := F) (K := K))

lemma traceToDual_apply (v u : K) :
    traceToDual F K v u = Algebra.trace F K (u * v) := rfl

lemma finrank_orth (U : Submodule F K) :
    Module.finrank F (orth F K U) + Module.finrank F U = Module.finrank F K := by
  let φ : K →ₗ[F] Module.Dual F U :=
    (Submodule.dualRestrict U).comp (traceToDual F K).toLinearMap
  have hker : LinearMap.ker φ = orth F K U := by
    ext v
    rw [LinearMap.mem_ker, mem_orth]
    constructor
    · intro hv u hu
      have h0 : φ v ⟨u, hu⟩ = 0 := by rw [hv]; rfl
      change Algebra.trace F K (u * v) = 0 at h0
      rw [trSum_one_eq_algebraMap_trace, h0, map_zero]
    · intro hv
      ext ⟨u, hu⟩
      change Algebra.trace F K (u * v) = 0
      apply FaithfulSMul.algebraMap_injective F K
      rw [map_zero, ← trSum_one_eq_algebraMap_trace]
      exact hv u hu
  have hsurj : Function.Surjective φ := by
    intro f
    obtain ⟨W, hW⟩ := Submodule.exists_isCompl U
    let g : Module.Dual F K := f.comp (Submodule.projectionOnto U W hW)
    refine ⟨(traceToDual F K).symm g, ?_⟩
    ext ⟨u, hu⟩
    change (traceToDual F K ((traceToDual F K).symm g)) u = f ⟨u, hu⟩
    rw [(traceToDual F K).apply_symm_apply g]
    change f (Submodule.projectionOnto U W hW (⟨u, hu⟩ : U)) = f ⟨u, hu⟩
    rw [Submodule.projectionOnto_apply_left hW ⟨u, hu⟩]
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [hker, hrange, finrank_top, Subspace.dual_finrank_eq] at hdim
  omega

lemma le_orth_orth (U : Submodule F K) : U ≤ orth F K (orth F K U) := by
  intro u hu v hv
  rw [mul_comm]
  exact hv u hu

lemma orth_orth (U : Submodule F K) : orth F K (orth F K U) = U := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq (le_orth_orth U)
  have h1 := finrank_orth (F := F) (K := K) U
  have h2 := finrank_orth (F := F) (K := K) (orth F K U)
  omega

lemma orth_antitone {U V : Submodule F K} (h : U ≤ V) : orth F K V ≤ orth F K U :=
  fun _ hv u hu => hv u (h hu)

lemma orth_sup (U V : Submodule F K) : orth F K (U ⊔ V) = orth F K U ⊓ orth F K V := by
  apply le_antisymm
  · exact le_inf (orth_antitone le_sup_left) (orth_antitone le_sup_right)
  · intro v ⟨hU, hV⟩ x hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, w, hw, rfl⟩
    rw [add_mul, map_add, hU u hu, hV w hw, add_zero]

lemma orth_inf (U V : Submodule F K) : orth F K (U ⊓ V) = orth F K U ⊔ orth F K V := by
  have h := orth_sup (orth F K U) (orth F K V)
  rw [orth_orth, orth_orth] at h
  rw [← h, orth_orth]

lemma exists_orth_trace_ne_zero {U : Submodule F K} {x : K} (hx : x ∉ U) :
    ∃ v ∈ orth F K U, trSum F K 1 (x * v) ≠ 0 := by
  by_contra h
  push Not at h
  have hmem : x ∈ orth F K (orth F K U) := fun v hv => by rw [mul_comm]; exact h v hv
  rw [orth_orth] at hmem
  exact hx hmem

lemma orth_ker_trSum {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) :
    orth F K (LinearMap.ker (trSum F K m)) = subF F K m := by
  have hle : subF F K m ≤ orth F K (LinearMap.ker (trSum F K m)) := by
    intro v hv u hu
    rw [LinearMap.mem_ker] at hu
    rw [← relTr_trSum (m := 1) (r := m) (by decide) (one_dvd m) hmn,
      mul_comm, trSum_mul_left_of_mem_subF hv, hu, mul_zero, map_zero]
  have hdim : Module.finrank F (subF F K m) =
      Module.finrank F (orth F K (LinearMap.ker (trSum F K m))) := by
    have h1 := finrank_ker_trSum (F := F) (K := K) hm0 hmn
    have h2 := finrank_orth (F := F) (K := K) (LinearMap.ker (trSum F K m))
    have h3 := finrank_subF_of_dvd (F := F) (K := K) hm0 hmn
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

lemma orth_subF {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K) :
    orth F K (subF F K m) = LinearMap.ker (trSum F K m) := by
  rw [← orth_ker_trSum hm0 hmn, orth_orth]

lemma orth_mul_left {a : K} (ha : a ≠ 0) (U : Submodule F K) :
    orth F K (U.map (LinearMap.mulLeft F a)) =
      (orth F K U).map (LinearMap.mulLeft F a⁻¹) := by
  ext v
  simp only [mem_orth, Submodule.mem_map, LinearMap.mulLeft_apply]
  constructor
  · intro hv
    refine ⟨a * v, fun u hu => ?_, by rw [inv_mul_cancel_left₀ ha]⟩
    have h1 := hv (a * u) ⟨u, hu, rfl⟩
    have heq : u * (a * v) = a * u * v := by ring
    rw [heq]; exact h1
  · rintro ⟨w, hw, rfl⟩ _ ⟨u, hu, rfl⟩
    have heq : a * u * (a⁻¹ * w) = u * w := by
      calc a * u * (a⁻¹ * w) = (a * a⁻¹) * (u * w) := by ring
        _ = u * w := by rw [mul_inv_cancel₀ ha, one_mul]
    rw [heq]
    exact hw u hu

@[expose] noncomputable def traceAdjoint (L : K →ₗ[F] K) : K →ₗ[F] K :=
  (traceToDual F K).symm.toLinearMap.comp (L.dualMap.comp (traceToDual F K).toLinearMap)

lemma trSum_traceAdjoint (L : K →ₗ[F] K) (u v : K) :
    trSum F K 1 (L u * v) = trSum F K 1 (u * traceAdjoint L v) := by
  rw [trSum_one_eq_algebraMap_trace, trSum_one_eq_algebraMap_trace]
  congr 1
  have h1 : traceToDual F K (traceAdjoint L v) u = Algebra.trace F K (u * traceAdjoint L v) := rfl
  have h2 : traceToDual F K (traceAdjoint L v) = L.dualMap (traceToDual F K v) :=
    (traceToDual F K).apply_symm_apply _
  rw [← h1, h2]
  rfl

lemma range_traceAdjoint (L : K →ₗ[F] K) :
    LinearMap.range (traceAdjoint L) = orth F K (LinearMap.ker L) := by
  have hle : LinearMap.range (traceAdjoint L) ≤ orth F K (LinearMap.ker L) := by
    rintro _ ⟨w, rfl⟩ u hu
    rw [LinearMap.mem_ker] at hu
    rw [← trSum_traceAdjoint, hu, zero_mul, map_zero]
  have hker : LinearMap.ker (traceAdjoint L) = orth F K (LinearMap.range L) := by
    ext v
    simp only [LinearMap.mem_ker, mem_orth, LinearMap.mem_range]
    constructor
    · rintro hv _ ⟨u, rfl⟩
      rw [trSum_traceAdjoint, hv, mul_zero, map_zero]
    · intro hv
      apply trSum_nondegenerate (F := F)
      intro u
      rw [mul_comm, ← trSum_traceAdjoint]
      exact hv (L u) ⟨u, rfl⟩
  have hdim : Module.finrank F (LinearMap.range (traceAdjoint L)) =
      Module.finrank F (orth F K (LinearMap.ker L)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (traceAdjoint L)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    have h3 := finrank_orth (F := F) (K := K) (LinearMap.range L)
    have h4 := finrank_orth (F := F) (K := K) (LinearMap.ker L)
    rw [hker] at h1
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-! ### Power map `x ↦ x^(q^k + 1)` properties -/

omit [CharP F 2] in
lemma pow_e_eq_one_iff_gcd {k : ℕ} (_hk0 : 0 < k) {u : K} (hu : u ≠ 0) :
    u ^ (Fintype.card F ^ k + 1) = 1 ↔
      u ^ Nat.gcd (Fintype.card F ^ k + 1) (Fintype.card F ^ Module.finrank F K - 1) = 1 := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  set e := q ^ k + 1
  set g := Nat.gcd e (q ^ n - 1)
  constructor
  · intro he
    set uu : Kˣ := Units.mk0 u hu
    have hu1 : uu ^ e = 1 := Units.ext (by simpa [uu] using he)
    have hu2 : uu ^ (q ^ n - 1) = 1 := by
      have hcard : Fintype.card Kˣ = q ^ n - 1 := by
        rw [Fintype.card_units, card_K_eq_pow (F := F)]
      rw [← hcard]; exact pow_card_eq_one
    have hord : orderOf uu ∣ g :=
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hu1) (orderOf_dvd_of_pow_eq_one hu2)
    have hug : uu ^ g = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
    have hval : ((uu : K)) ^ g = 1 := by
      rw [← Units.val_pow_eq_pow_val, hug, Units.val_one]
    simpa [uu] using hval
  · intro hg
    rcases Nat.gcd_dvd_left e (q ^ n - 1) with ⟨t, ht⟩
    rw [ht, pow_mul, hg, one_pow]

lemma pow_e_bijective_of_odd_quot {k : ℕ} (hk0 : 0 < k)
    (hodd : Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K))) :
    Function.Bijective (fun x : K => x ^ (Fintype.card F ^ k + 1)) := by
  set q := Fintype.card F
  set n := Module.finrank F K
  have hgcd : Nat.gcd (q ^ k + 1) (q ^ n - 1) = 1 := by
    rw [nat_gcd_pow_add_one_pow_sub_one (one_lt_card_F (F := F)) (card_F_even (F := F))
      hk0 (finrank_pos_FK (F := F) (K := K))]
    have hne : ¬ Even (n / Nat.gcd k n) := Nat.not_even_iff_odd.mpr hodd
    exact ite_eq_right_iff.mpr (fun h => (hne h).elim)
  refine (Finite.injective_iff_bijective).mp ?_
  intro x y hxy
  dsimp only at hxy
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (Nat.succ_ne_zero _)] at hxy
    by_contra hy0; exact pow_ne_zero _ (Ne.symm hy0) hxy.symm
  · by_cases hy : y = 0
    · subst hy
      rw [zero_pow (Nat.succ_ne_zero _)] at hxy
      exact (pow_ne_zero _ hx hxy).elim
    · have huv : (x⁻¹ * y) ^ (q ^ k + 1) = 1 := by
        rw [mul_pow, inv_pow, ← hxy, inv_mul_cancel₀ (pow_ne_zero _ hx)]
      have h1 : (x⁻¹ * y) ^ 1 = 1 := by
        have := (pow_e_eq_one_iff_gcd (F := F) hk0 (mul_ne_zero (inv_ne_zero hx) hy)).mp huv
        rwa [hgcd] at this
      rw [pow_one] at h1
      calc x = x * (x⁻¹ * y) := by rw [h1, mul_one]
        _ = y := mul_inv_cancel_left₀ hx y

lemma pow_e_eq_iff_of_even_quot {k : ℕ} (hk0 : 0 < k)
    (heven : Even (Module.finrank F K / Nat.gcd k (Module.finrank F K)))
    {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    u ^ (Fintype.card F ^ k + 1) = v ^ (Fintype.card F ^ k + 1) ↔
      (u⁻¹ * v) ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K) + 1) = 1 := by
  set q := Fintype.card F
  set n := Module.finrank F K
  have hgcd : Nat.gcd (q ^ k + 1) (q ^ n - 1) = q ^ Nat.gcd k n + 1 := by
    rw [nat_gcd_pow_add_one_pow_sub_one (one_lt_card_F (F := F)) (card_F_even (F := F))
      hk0 (finrank_pos_FK (F := F) (K := K))]
    exact ite_eq_left_iff.mpr (fun h => (h heven).elim)
  have heq : u ^ (q ^ k + 1) = v ^ (q ^ k + 1) ↔ (u⁻¹ * v) ^ (q ^ k + 1) = 1 := by
    rw [mul_pow, inv_pow]
    constructor
    · intro h; rw [← h, inv_mul_cancel₀ (pow_ne_zero _ hu)]
    · intro h
      calc u ^ (q ^ k + 1) = u ^ (q ^ k + 1) * ((u ^ (q ^ k + 1))⁻¹ * v ^ (q ^ k + 1)) := by
            rw [h, mul_one]
        _ = v ^ (q ^ k + 1) := mul_inv_cancel_left₀ (pow_ne_zero _ hu) _
  rw [heq, pow_e_eq_one_iff_gcd (F := F) hk0 (mul_ne_zero (inv_ne_zero hu) hv), hgcd]

lemma pow_e_bijOn_subF {k r : ℕ} (hk0 : 0 < k) (hr0 : 0 < r)
    (hodd : Odd (r / Nat.gcd k r)) :
    Set.BijOn (fun x : K => x ^ (Fintype.card F ^ k + 1)) (subF F K r : Set K) (subF F K r : Set K) := by
  set q := Fintype.card F
  have hgcd : Nat.gcd (q ^ k + 1) (q ^ r - 1) = 1 := by
    rw [nat_gcd_pow_add_one_pow_sub_one (one_lt_card_F (F := F)) (card_F_even (F := F)) hk0 hr0]
    have hne : ¬ Even (r / Nat.gcd k r) := Nat.not_even_iff_odd.mpr hodd
    exact ite_eq_right_iff.mpr (fun h => (hne h).elim)
  have hmaps : Set.MapsTo (fun x : K => x ^ (q ^ k + 1)) (subF F K r : Set K) (subF F K r : Set K) :=
    fun x hx => subF_pow_mem hx _
  have hinj : Set.InjOn (fun x : K => x ^ (q ^ k + 1)) (subF F K r : Set K) := by
    intro x hx y hy hxy
    dsimp only at hxy
    by_cases hx0 : x = 0
    · subst hx0
      rw [zero_pow (Nat.succ_ne_zero _)] at hxy
      by_contra hy0; exact pow_ne_zero _ (Ne.symm hy0) hxy.symm
    · by_cases hy0 : y = 0
      · subst hy0
        rw [zero_pow (Nat.succ_ne_zero _)] at hxy
        exact (pow_ne_zero _ hx0 hxy).elim
      · set z := x⁻¹ * y
        have hz0 : z ≠ 0 := mul_ne_zero (inv_ne_zero hx0) hy0
        have hz_sub : z ∈ subF F K r := subF_mul_mem (subF_inv_mem hx) hy
        have hze : z ^ (q ^ k + 1) = 1 := by
          rw [mul_pow, inv_pow, ← hxy, inv_mul_cancel₀ (pow_ne_zero _ hx0)]
        have hzr : z ^ (q ^ r - 1) = 1 := by
          have hqr : 1 ≤ q ^ r := Nat.one_le_pow _ _ (card_F_pos (F := F))
          have h1 : z ^ (q ^ r - 1) * z = 1 * z := by
            rw [← pow_succ, Nat.sub_add_cancel hqr, one_mul]; exact hz_sub
          exact mul_right_cancel₀ hz0 h1
        set uz : Kˣ := Units.mk0 z hz0
        have hord : orderOf uz ∣ 1 := by
          rw [← hgcd]
          exact Nat.dvd_gcd
            (orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [uz] using hze)))
            (orderOf_dvd_of_pow_eq_one (Units.ext (by simpa [uz] using hzr)))
        have huz1 : uz = 1 := by
          have := orderOf_dvd_iff_pow_eq_one.mp hord
          simpa using this
        have hz1 : x⁻¹ * y = 1 := congrArg Units.val huz1
        calc x = x * (x⁻¹ * y) := by rw [hz1, mul_one]
          _ = y := mul_inv_cancel_left₀ hx0 y
  refine ⟨hmaps, hinj, ?_⟩
  let g : subF F K r → subF F K r := fun x => ⟨x.1 ^ (q ^ k + 1), hmaps x.2⟩
  have hginj : Function.Injective g := fun a b hab =>
    Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
  have hgsurj : Function.Surjective g := (Finite.injective_iff_surjective).mp hginj
  intro y hy
  obtain ⟨⟨x, hx⟩, hgx⟩ := hgsurj ⟨y, hy⟩
  exact ⟨x, hx, congrArg Subtype.val hgx⟩

/-! ### Unique `q`-linear polynomial representation of `F`-linear endomorphisms -/

lemma exists_unique_qLinear_poly (L : K →ₗ[F] K) :
    ∃! a : Fin (Module.finrank F K) → K,
      ∀ x : K, L x = ∑ i : Fin (Module.finrank F K), a i * x ^ (Fintype.card F ^ i.1) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  let evalQ : (Fin n → K) →ₗ[F] (K →ₗ[F] K) :=
    { toFun := fun a =>
        { toFun := fun x => ∑ i : Fin n, a i * x ^ (q ^ i.1)
          map_add' := fun x y => by
            change (∑ i : Fin n, a i * (x + y) ^ (q ^ i.1)) =
              (∑ i : Fin n, a i * x ^ (q ^ i.1)) + (∑ i : Fin n, a i * y ^ (q ^ i.1))
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _
            rw [pow_q_add (F := F), mul_add]
          map_smul' := fun c x => by
            change (∑ i : Fin n, a i * (c • x) ^ (q ^ i.1)) = c • (∑ i : Fin n, a i * x ^ (q ^ i.1))
            conv_rhs => rw [Algebra.smul_def, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _
            rw [Algebra.smul_def, mul_pow, pow_q_algebraMap (F := F) (K := K)]
            ring }
      map_add' := fun a b => by
        ext x; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
          add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by
        ext x
        change (∑ i : Fin n, (c • a i) * x ^ (q ^ i.1)) = c • (∑ i : Fin n, a i * x ^ (q ^ i.1))
        conv_rhs => rw [Algebra.smul_def, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        rw [Algebra.smul_def]; ring }
  have hinj : Function.Injective evalQ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    let P : Polynomial K := ∑ i : Fin n, Polynomial.C (a i) * Polynomial.X ^ (q ^ i.1)
    have hP0 : P = 0 := by
      by_contra hPne
      have hdeg_le : P.natDegree ≤ q ^ (n - 1) := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [Polynomial.natDegree_X_pow]
        exact Nat.pow_le_pow_right (card_F_pos (F := F)) (Nat.le_sub_one_of_lt i.2)
      have hdeg : P.natDegree < q ^ n := by
        have hn1 : n - 1 < n := Nat.sub_lt (finrank_pos_FK (F := F) (K := K)) (by decide)
        exact lt_of_le_of_lt hdeg_le (Nat.pow_lt_pow_right (one_lt_card_F (F := F)) hn1)
      have hroots : (Finset.univ : Finset K) ⊆ P.roots.toFinset := by
        intro x _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        have hx := congrArg (fun f : K →ₗ[F] K => f x) ha
        simpa [P, evalQ, Polynomial.eval_finsetSum] using hx
      have hcard : Fintype.card K ≤ P.natDegree :=
        le_trans (Finset.card_le_card hroots)
          (le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' _))
      have hcard_eq : Fintype.card K = q ^ n := card_K_eq_pow (F := F)
      omega
    funext i
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff (q ^ i.1)) hP0
    rw [Polynomial.coeff_zero] at hcoeff
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
    rw [Finset.sum_eq_single i] at hcoeff
    · simpa using hcoeff
    · intro j _ hji
      have hne : q ^ i.1 ≠ q ^ j.1 := fun h =>
        hji (Fin.ext (Nat.pow_right_injective (one_lt_card_F (F := F)) h).symm)
      simp [hne]
    · intro hni; exact (hni (Finset.mem_univ i)).elim
  have hsurj : Function.Surjective evalQ := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hinj
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Module.finrank_linearMap]
  obtain ⟨a, ha⟩ := hsurj L
  refine ⟨a, fun x => (congrArg (fun f : K →ₗ[F] K => f x) ha).symm, fun b hb => ?_⟩
  apply hinj
  rw [ha]
  ext x
  exact (hb x).symm

end CharTwoBasics

end EvenCharPermPoly
