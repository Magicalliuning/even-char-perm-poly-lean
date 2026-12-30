module

public import EvenCharPermPoly.GeneralCriteria

public section

namespace EvenCharPermPoly

section ExplicitCases

variable {F K : Type} [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K] [Algebra F K]

/-! ### Theorem 6 (`rank_1` in arXiv:2612.46533) -/

lemma perm_rank_one_iff_proof
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (A L : K →ₗ[F] K) (α β : K) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hL : ∀ x : K, L x = α * ∑ i ∈ Finset.range (Module.finrank F K), (β * x) ^ (Fintype.card F ^ i)) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      (Module.finrank F (LinearMap.ker A) = 0 ∧
        ∃ u₀ : K, A u₀ = α ∧
          (β * u₀ ^ (Fintype.card F ^ k + 1)) ^
            (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) =
            β * u₀ ^ (Fintype.card F ^ k + 1) ∧
          (∑ i ∈ Finset.range (Module.finrank F K),
            (β * u₀ ^ (Fintype.card F ^ k + 1)) ^ (Fintype.card F ^ i)) = 0) ∨
      (∃ lam : K, lam ≠ 0 ∧
        (LinearMap.ker A : Set K) = {x : K | ∃ c : F, x = algebraMap F K c * lam} ∧
        α ∉ LinearMap.range A ∧
        (β * lam ^ (Fintype.card F ^ k + 1)) ^
          (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) =
          β * lam ^ (Fintype.card F ^ k + 1) ∧
        (∑ i ∈ Finset.range (Module.finrank F K),
          (β * lam ^ (Fintype.card F ^ k + 1)) ^ (Fintype.card F ^ i)) ≠ 0) := by
  set q := Fintype.card F
  set n := Module.finrank F K
  set d := Nat.gcd k n
  set e := q ^ k + 1
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left n hk0
  have hdn : d ∣ n := Nat.gcd_dvd_right k n
  have hL_eq : ∀ x : K, L x = α * trSum F K 1 (β * x) := fun x => by
    rw [hL x, trSum_one_apply]
  have himL : LinearMap.range L = Submodule.span F {α} := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [hL_eq x, trSum_one_eq_algebraMap_trace, mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      have hsurj : (1 : K) ∈ LinearMap.range (trSum F K 1) := by
        rw [range_trSum (m := 1) (by decide) (one_dvd _)]; exact subF_one_mem 1
      rcases hsurj with ⟨y, hy⟩
      refine ⟨β⁻¹ * y, ?_⟩
      rw [hL_eq, mul_inv_cancel_left₀ hβ, hy, mul_one]
  have hrankL : Module.finrank F (LinearMap.range L) = 1 := by
    rw [himL, finrank_span_singleton hα]
  -- Reduce Theorem 1 to: `∀ u ≠ 0, A u ∈ range L → β * u^e ∈ subF d ∧ A u + L (u^e) ≠ 0`.
  have hstep1 : Function.Bijective (fun x : K => A x + L (x ^ e)) ↔
      ∀ u : K, u ≠ 0 → A u ∈ LinearMap.range L →
        β * u ^ e ∈ subF F K d ∧ A u + L (u ^ e) ≠ 0 := by
    rw [perm_criterion_kernel_trace_proof k hk0 hkn A L]
    constructor
    · intro h u hu0 hAu
      have hβ_sub : β * u ^ e ∈ subF F K d := by
        rw [← orth_ker_trSum hd0 hdn, mem_orth]
        intro w hw
        by_contra htr_ne
        have hmem_F : trSum F K 1 (w * (β * u ^ e)) ∈ subF F K 1 :=
          trSum_mem_subF (m := 1) (by decide) (one_dvd _) _
        obtain ⟨c₀, hc₀⟩ := (mem_subF_one_iff _).mp hmem_F
        have hc₀0 : c₀ ≠ 0 := by intro h0; subst h0; simp at hc₀; exact htr_ne hc₀.symm
        have hAuL : A u + L (u ^ e) ∈ LinearMap.range L := Submodule.add_mem _ hAu ⟨u ^ e, rfl⟩
        rw [himL, Submodule.mem_span_singleton] at hAuL
        rcases hAuL with ⟨c₁, hc₁⟩
        apply h u hu0 hAu
        refine ⟨(c₁ * c₀⁻¹) • w, ?_, ?_⟩
        · change trSum F K d ((c₁ * c₀⁻¹) • w) = 0
          rw [map_smul, LinearMap.mem_ker.mp hw, smul_zero]
        · rw [← hc₁, hL_eq, mul_smul_comm, mul_smul_comm, map_smul, Algebra.smul_def (r := c₁ * c₀⁻¹)]
          have hcomm : β * (u ^ e * w) = w * (β * u ^ e) := by ring
          rw [hcomm, ← hc₀, map_mul, Algebra.smul_def]
          have hc₀K : algebraMap F K c₀ ≠ 0 := fun h0 =>
            hc₀0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
          calc algebraMap F K c₁ * α
              = α * (algebraMap F K c₁ * ((algebraMap F K c₀)⁻¹ * algebraMap F K c₀)) := by
                  rw [inv_mul_cancel₀ hc₀K, mul_one, mul_comm]
            _ = α * (algebraMap F K c₁ * algebraMap F K c₀⁻¹ * algebraMap F K c₀) := by
                  rw [map_inv₀]; ring
      refine ⟨hβ_sub, ?_⟩
      intro h0
      apply h u hu0 hAu
      refine ⟨0, ?_, ?_⟩
      · change trSum F K d 0 = 0; exact map_zero _
      · rw [mul_zero, map_zero]; exact h0
    · intro h u hu0 hAu ⟨w, hw0, hw_eq⟩
      obtain ⟨hβ_sub, hne0⟩ := h u hu0 hAu
      have hLw0 : L (u ^ e * w) = 0 := by
        rw [hL_eq]
        have hcomm : β * (u ^ e * w) = w * (β * u ^ e) := by ring
        rw [hcomm]
        have horth : β * u ^ e ∈ orth F K (LinearMap.ker (trSum F K d)) := by
          rw [orth_ker_trSum hd0 hdn]; exact hβ_sub
        rw [horth w hw0, mul_zero]
      rw [hLw0] at hw_eq
      exact hne0 hw_eq
  rw [hstep1]
  constructor
  · intro hall
    have hperm : Function.Bijective (fun x : K => A x + L (x ^ e)) := hstep1.mpr hall
    obtain ⟨hsup, hinf, _⟩ := finrank_relations_of_perm_proof k hk0 hkn A L hperm
    have hnull_le : Module.finrank F (LinearMap.ker A) ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnull_le with hnull0 | hnull1
    · left
      have hAbij : Function.Bijective A := by
        have hinj : Function.Injective A :=
          LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hnull0)
        exact (Finite.injective_iff_bijective).mp hinj
      obtain ⟨u₀, hu₀⟩ := hAbij.2 α
      have hu₀0 : u₀ ≠ 0 := fun h0 => hα (by rw [← hu₀, h0, map_zero])
      have hAu₀_mem : A u₀ ∈ LinearMap.range L := by
        rw [hu₀, himL]; exact Submodule.subset_span rfl
      obtain ⟨hβ_sub, _⟩ := hall u₀ hu₀0 hAu₀_mem
      have htr0 : trSum F K 1 (β * u₀ ^ e) = 0 := by
        by_contra htr_ne
        have hmem_F : trSum F K 1 (β * u₀ ^ e) ∈ subF F K 1 :=
          trSum_mem_subF (m := 1) (by decide) (one_dvd _) _
        obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp hmem_F
        have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact htr_ne hc.symm
        have ht0 : c⁻¹ • u₀ ≠ 0 := smul_ne_zero (inv_ne_zero hc0) hu₀0
        have hAt : A (c⁻¹ • u₀) ∈ LinearMap.range L := by
          rw [map_smul]; exact Submodule.smul_mem _ _ hAu₀_mem
        have hne := (hall (c⁻¹ • u₀) ht0 hAt).2
        apply hne
        rw [map_smul, hu₀, hL_eq]
        have hpow : (c⁻¹ • u₀) ^ e = algebraMap F K (c⁻¹ ^ 2) * u₀ ^ e := by
          rw [Algebra.smul_def, mul_pow]
          have : (algebraMap F K c⁻¹) ^ e = algebraMap F K (c⁻¹ ^ 2) := by
            dsimp only [e]; rw [pow_succ, pow_q_algebraMap (F := F) (K := K), map_pow, sq]
          rw [this]
        rw [hpow, mul_left_comm, trSum_mul_left_of_mem_subF (m := 1) ((mem_subF_one_iff _).mpr ⟨c⁻¹ ^ 2, rfl⟩),
          ← hc, Algebra.smul_def, map_pow, sq, map_inv₀]
        have hcK : algebraMap F K c ≠ 0 := fun h0 =>
          hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
        have hcalc : (algebraMap F K c)⁻¹ * α +
            α * ((algebraMap F K c)⁻¹ * (algebraMap F K c)⁻¹ * algebraMap F K c) =
            (algebraMap F K c)⁻¹ * α + (algebraMap F K c)⁻¹ * α := by
          rw [mul_assoc ((algebraMap F K c)⁻¹), inv_mul_cancel₀ hcK, mul_one, mul_comm α]
        rw [hcalc, add_self_K F]
      refine ⟨hnull0, u₀, hu₀, hβ_sub, ?_⟩
      rwa [← trSum_one_apply]
    · right
      have hker_ne : LinearMap.ker A ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hnull1; omega
      obtain ⟨lam, hlam_ker, hlam0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hker_eq : LinearMap.ker A = Submodule.span F {lam} := by
        symm
        apply Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hlam_ker))
        rw [finrank_span_singleton hlam0, hnull1]
      have hα_nmem : α ∉ LinearMap.range A := by
        intro hαA
        have him_le : LinearMap.range L ≤ LinearMap.range A := by
          rw [himL, Submodule.span_le, Set.singleton_subset_iff]; exact hαA
        rw [sup_eq_left.mpr him_le] at hsup
        have hrn := LinearMap.finrank_range_add_finrank_ker A
        rw [hsup, finrank_top, hnull1] at hrn
        omega
      obtain ⟨hβ_sub, hne0⟩ := hall lam hlam0 (by rw [LinearMap.mem_ker.mp hlam_ker]; exact Submodule.zero_mem _)
      rw [LinearMap.mem_ker.mp hlam_ker, zero_add, hL_eq] at hne0
      have htr_ne : trSum F K 1 (β * lam ^ e) ≠ 0 := fun h0 => hne0 (by rw [h0, mul_zero])
      refine ⟨lam, hlam0, ?_, hα_nmem, hβ_sub, ?_⟩
      · rw [hker_eq]; ext x
        simp only [SetLike.mem_coe, Submodule.mem_span_singleton, Set.mem_ofPred_eq, Algebra.smul_def]
        exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
      · rwa [← trSum_one_apply]
  · rintro (⟨hnull0, u₀, hu₀, hβ_sub, htr0⟩ | ⟨lam, hlam0, hker_set, hα_nmem, hβ_sub, htr_ne⟩)
    · intro u hu0 hAu
      rw [himL, Submodule.mem_span_singleton] at hAu
      rcases hAu with ⟨c, hc⟩
      have hinj : Function.Injective A :=
        LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hnull0)
      have hu_eq : u = c • u₀ := hinj (by rw [map_smul, hu₀, hc])
      have hc0 : c ≠ 0 := fun h0 => hu0 (by rw [hu_eq, h0, zero_smul])
      have hpow : u ^ e = algebraMap F K (c ^ 2) * u₀ ^ e := by
        rw [hu_eq, Algebra.smul_def, mul_pow]
        have : (algebraMap F K c) ^ e = algebraMap F K (c ^ 2) := by
          dsimp only [e]; rw [pow_succ, pow_q_algebraMap (F := F) (K := K), map_pow, sq]
        rw [this]
      refine ⟨?_, ?_⟩
      · rw [hpow, mul_left_comm]
        exact subF_mul_mem (subF_le_of_dvd (one_dvd d) ((mem_subF_one_iff _).mpr ⟨c ^ 2, rfl⟩)) hβ_sub
      · rw [← hc, hL_eq, hpow, mul_left_comm,
          trSum_mul_left_of_mem_subF (m := 1) ((mem_subF_one_iff _).mpr ⟨c ^ 2, rfl⟩)]
        rw [← trSum_one_apply] at htr0
        rw [htr0, mul_zero, mul_zero, add_zero]
        exact smul_ne_zero hc0 hα
    · intro u hu0 hAu
      rw [himL, Submodule.mem_span_singleton] at hAu
      rcases hAu with ⟨c, hc⟩
      have hc0 : c = 0 := by
        by_contra hne
        apply hα_nmem
        refine ⟨c⁻¹ • u, ?_⟩
        rw [map_smul, ← hc, inv_smul_smul₀ hne]
      have hu_ker : u ∈ (LinearMap.ker A : Set K) := by
        show A u = 0; rw [← hc, hc0, zero_smul]
      rw [hker_set] at hu_ker
      rcases hu_ker with ⟨t, rfl⟩
      have ht0 : t ≠ 0 := fun h0 => hu0 (by rw [h0, map_zero, zero_mul])
      have hpow : (algebraMap F K t * lam) ^ e = algebraMap F K (t ^ 2) * lam ^ e := by
        rw [mul_pow]
        have : (algebraMap F K t) ^ e = algebraMap F K (t ^ 2) := by
          dsimp only [e]; rw [pow_succ, pow_q_algebraMap (F := F) (K := K), map_pow, sq]
        rw [this]
      refine ⟨?_, ?_⟩
      · rw [hpow, mul_left_comm]
        exact subF_mul_mem (subF_le_of_dvd (one_dvd d) ((mem_subF_one_iff _).mpr ⟨t ^ 2, rfl⟩)) hβ_sub
      · have hAu0 : A (algebraMap F K t * lam) = 0 := by rw [← hc, hc0, zero_smul]
        rw [hAu0, zero_add, hL_eq, hpow, mul_left_comm,
          trSum_mul_left_of_mem_subF (m := 1) ((mem_subF_one_iff _).mpr ⟨t ^ 2, rfl⟩)]
        rw [← trSum_one_apply] at htr_ne
        have ht2 : algebraMap F K (t ^ 2) ≠ 0 := fun h0 =>
          pow_ne_zero 2 ht0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
        exact mul_ne_zero hα (mul_ne_zero ht2 htr_ne)

/-! ### Helper: Trace over `F_2` and Artin–Schreier criterion in `F_q` -/

lemma pow_two_add_K (F : Type) [Field F] [CharP F 2] {K : Type} [Field K] [Algebra F K]
    (j : ℕ) (x y : K) :
    (x + y) ^ (2 ^ j) = x ^ (2 ^ j) + y ^ (2 ^ j) := by
  have : CharP K 2 := charP_two_K F K
  have : ExpChar K 2 := ExpChar.prime (by decide : Nat.Prime 2)
  exact add_pow_expChar_pow x y 2 j

lemma pow_two_sum_K (F : Type) [Field F] [CharP F 2] {K : Type} [Field K] [Algebra F K]
    {ι : Type*} (s : Finset ι) (f : ι → K) (j : ℕ) :
    (∑ a ∈ s, f a) ^ (2 ^ j) = ∑ a ∈ s, (f a) ^ (2 ^ j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (pow_ne_zero j (by decide : 2 ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, pow_two_add_K F, ih, Finset.sum_insert ha]

omit [Fintype K] in
lemma pow_card_add (x y : K) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  simpa only [pow_one] using pow_q_add (F := F) 1 x y

lemma relTr_mem_subF_one {m : ℕ} (hm0 : 0 < m) {x : K} (hx : x ∈ subF F K m) :
    relTr F K m 1 x ∈ subF F K 1 := by
  rw [mem_subF, pow_one]
  change (∑ i ∈ Finset.range (m / 1), x ^ (Fintype.card F ^ (1 * i))) ^ Fintype.card F =
    ∑ i ∈ Finset.range (m / 1), x ^ (Fintype.card F ^ (1 * i))
  simp only [Nat.div_one, one_mul]
  have h1 := pow_q_sum (F := F) (Finset.range m) (fun i => x ^ (Fintype.card F ^ i)) 1
  simp only [pow_one] at h1
  rw [h1]
  have hp : ∀ i : ℕ, (x ^ (Fintype.card F ^ i)) ^ Fintype.card F = x ^ (Fintype.card F ^ (i + 1)) :=
    fun i => by rw [← pow_mul, ← pow_succ]
  simp_rw [hp]
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [hm', Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [pow_zero, pow_one]
  rw [← hm', hx, add_comm]

@[expose] noncomputable def relTrToF (F K : Type) [Field F] [Fintype F] [CharP F 2]
    [Field K] [Fintype K] [Algebra F K] (m : ℕ) (hm0 : 0 < m) : subF F K m →ₗ[F] F where
  toFun x := Classical.choose ((mem_subF_one_iff (relTr F K m 1 x.1)).mp (relTr_mem_subF_one hm0 x.2))
  map_add' x y := by
    apply FaithfulSMul.algebraMap_injective F K
    rw [map_add, Classical.choose_spec ((mem_subF_one_iff _).mp (relTr_mem_subF_one hm0 (x + y).2)),
      Classical.choose_spec ((mem_subF_one_iff _).mp (relTr_mem_subF_one hm0 x.2)),
      Classical.choose_spec ((mem_subF_one_iff _).mp (relTr_mem_subF_one hm0 y.2))]
    exact map_add (relTr F K m 1) x.1 y.1
  map_smul' c x := by
    apply FaithfulSMul.algebraMap_injective F K
    rw [RingHom.id_apply, smul_eq_mul, map_mul,
      Classical.choose_spec ((mem_subF_one_iff _).mp (relTr_mem_subF_one hm0 (c • x).2)),
      Classical.choose_spec ((mem_subF_one_iff _).mp (relTr_mem_subF_one hm0 x.2)),
      ← Algebra.smul_def]
    exact map_smul (relTr F K m 1) c x.1

lemma algebraMap_relTrToF {m : ℕ} (hm0 : 0 < m) (x : subF F K m) :
    algebraMap F K (relTrToF F K m hm0 x) = relTr F K m 1 x.1 :=
  Classical.choose_spec ((mem_subF_one_iff _).mp (relTr_mem_subF_one hm0 x.2))

/-- Additive Hilbert 90 for `F_q / F_2`: for `γ ∈ F_q ⊆ K`, `∃ y ∈ F_q, y^2 + y = γ`
if and only if `Tr_{F_q / F_2}(γ) = 0`, and `Tr_{F_q / F_2}(γ) ∈ {0, 1}`. -/
lemma absTr_mem_zero_one {γ : K} (hγ : γ ∈ subF F K 1) :
    (∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F)), γ ^ (2 ^ j)) = 0 ∨
    (∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F)), γ ^ (2 ^ j)) = 1 := by
  set m := Nat.log 2 (Fintype.card F)
  have hm0 : 0 < m := by
    have hq2 : 2 ≤ Fintype.card F := one_lt_card_F (F := F)
    have hqpow : Fintype.card F = 2 ^ m := card_F_eq_two_pow (F := F)
    by_contra hm; push Not at hm
    have : m = 0 := Nat.le_zero.mp hm
    rw [this, pow_zero] at hqpow; omega
  set s := ∑ j ∈ Finset.range m, γ ^ (2 ^ j)
  have hs2 : s ^ 2 = s := by
    have h1 : s ^ 2 = ∑ j ∈ Finset.range m, γ ^ (2 ^ (j + 1)) := by
      simpa only [pow_one] using (pow_two_sum_K F (Finset.range m) (fun j => γ ^ (2 ^ j)) 1).trans
        (Finset.sum_congr rfl fun j _ => by rw [← pow_mul, pow_one, ← pow_succ])
    rw [h1]
    change (∑ j ∈ Finset.range m, γ ^ (2 ^ (j + 1))) = ∑ j ∈ Finset.range m, γ ^ (2 ^ j)
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [hm', Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [pow_zero, pow_one]
    have hγq : γ ^ (2 ^ (m' + 1)) = γ := by
      rw [← hm', ← card_F_eq_two_pow (F := F)]
      rw [mem_subF, pow_one] at hγ; exact hγ
    rw [hγq, add_comm]
  have hfac : s * (s + 1) = 0 := by
    rw [mul_add, mul_one, ← sq, hs2, add_self_K F]
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr ((add_eq_zero_iff_eq_K F s 1).mp h1)

lemma exists_quad_root_iff_absTr_eq_zero {γ : K} (hγ : γ ∈ subF F K 1) :
    (∃ y : K, y ∈ subF F K 1 ∧ y ^ 2 + y = γ) ↔
      (∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F)), γ ^ (2 ^ j)) = 0 := by
  classical
  set m := Nat.log 2 (Fintype.card F)
  have hm0 : 0 < m := by
    have hq2 : 2 ≤ Fintype.card F := one_lt_card_F (F := F)
    have hqpow : Fintype.card F = 2 ^ m := card_F_eq_two_pow (F := F)
    by_contra hm; push Not at hm
    have : m = 0 := Nat.le_zero.mp hm
    rw [this, pow_zero] at hqpow; omega
  have htr_quad : ∀ y : K, y ∈ subF F K 1 →
      (∑ j ∈ Finset.range m, (y ^ 2 + y) ^ (2 ^ j)) = 0 := by
    intro y hy
    have hsplit : (∑ j ∈ Finset.range m, (y ^ 2 + y) ^ (2 ^ j)) =
        (∑ j ∈ Finset.range m, y ^ (2 ^ (j + 1))) + (∑ j ∈ Finset.range m, y ^ (2 ^ j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [pow_two_add_K F, ← pow_mul, mul_comm 2, ← pow_succ]
    rw [hsplit]
    have hshift : (∑ j ∈ Finset.range m, y ^ (2 ^ (j + 1))) = ∑ j ∈ Finset.range m, y ^ (2 ^ j) := by
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [hm', Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [pow_zero, pow_one, ← hm']
      have hyq : y ^ (2 ^ m) = y := by
        rw [← card_F_eq_two_pow (F := F)]
        rw [mem_subF, pow_one] at hy; exact hy
      rw [hyq, add_comm]
    rw [hshift, add_self_K F]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact htr_quad y hy
  · intro htr0
    -- Count cardinalities of `img = {y^2 + y | y ∈ subF 1}` and `ker = {z ∈ subF 1 | absTr z = 0}`!
    set S1 : Finset K := Finset.univ.filter fun y : K => y ∈ subF F K 1
    set Img : Finset K := S1.image (fun y : K => y ^ 2 + y)
    set Ker : Finset K := S1.filter fun z : K => (∑ j ∈ Finset.range m, z ^ (2 ^ j)) = 0
    have hS1_card : S1.card = Fintype.card F := by
      have h1 := card_subF_eq_of_dvd (F := F) (K := K) (m := 1) (by decide) (one_dvd _)
      rw [pow_one, Nat.card_eq_fintype_card, Fintype.card_of_subtype S1 (fun x => by simp [S1])] at h1
      exact h1
    have hImg_sub : Img ⊆ Ker := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hy1 : y ∈ subF F K 1 := (Finset.mem_filter.mp hy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, htr_quad y hy1⟩
      exact Submodule.add_mem _ (subF_pow_mem hy1 2) hy1
    -- Every fiber of `y ↦ y^2 + y` on `S1` has size 2 (`y` and `y + 1`), so `2 * Img.card = S1.card`.
    have hfib : ∀ z ∈ Img, (S1.filter fun y => y ^ 2 + y = z).card = 2 := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y₀, hy₀, rfl⟩
      have hy₀1 : y₀ ∈ subF F K 1 := (Finset.mem_filter.mp hy₀).2
      have hset : (S1.filter fun y => y ^ 2 + y = y₀ ^ 2 + y₀) = {y₀, y₀ + 1} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, heq⟩
          have h0 : (y + y₀) * (y + y₀ + 1) = 0 := by
            have : (y + y₀) * (y + y₀ + 1) = (y ^ 2 + y) + (y₀ ^ 2 + y₀) := by
              calc (y + y₀) * (y + y₀ + 1) = y ^ 2 + y₀ ^ 2 + (y * y₀ + y * y₀) + y + y₀ := by ring
                _ = (y ^ 2 + y) + (y₀ ^ 2 + y₀) := by rw [add_self_K F]; ring
            rw [this, heq, add_self_K F]
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Or.inl ((add_eq_zero_iff_eq_K F y y₀).mp h1)
          · right
            have h3 : y + (y₀ + 1) = 0 := by rw [← add_assoc]; exact h2
            exact (add_eq_zero_iff_eq_K F y (y₀ + 1)).mp h3
        · rintro (rfl | rfl)
          · exact ⟨hy₀, rfl⟩
          · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Submodule.add_mem _ hy₀1 (subF_one_mem 1)⟩, ?_⟩
            calc (y₀ + 1) ^ 2 + (y₀ + 1) = y₀ ^ 2 + (y₀ + y₀) + (1 + 1) + y₀ := by ring
              _ = y₀ ^ 2 + y₀ := by rw [add_self_K F, add_self_K F]; ring
      rw [hset, Finset.card_pair]
      intro h0
      have h1 : y₀ + y₀ = y₀ + (y₀ + 1) := congrArg (y₀ + ·) h0
      rw [add_self_K F, ← add_assoc, add_self_K F, zero_add] at h1
      exact one_ne_zero h1.symm
    have hImg_card : 2 * Img.card = Fintype.card F := by
      have hpart := Finset.card_eq_sum_card_fiberwise (s := S1) (t := Img) (f := fun y : K => y ^ 2 + y)
        (fun y hy => Finset.mem_image_of_mem _ hy)
      rw [hS1_card, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm] at hpart
      exact hpart.symm
    -- Polynomial `∑ j < m, X^(2^j)` has degree `2^(m-1) = q / 2`, so `Ker.card ≤ q / 2 = Img.card`!
    have hKer_le : Ker.card ≤ 2 ^ (m - 1) := by
      let P : Polynomial K := ∑ j ∈ Finset.range m, Polynomial.X ^ (2 ^ j)
      have hP_ne : P ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun p : Polynomial K => p.coeff 1) h0
        rw [Polynomial.coeff_zero] at hcoeff
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hcoeff
        have hsum1 : (∑ j ∈ Finset.range m, if 1 = 2 ^ j then (1 : K) else 0) = 1 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj
            have hlt : 1 < 2 ^ j := one_lt_pow₀ (by decide : 1 < 2) hj
            simp [Nat.ne_of_lt hlt]
          · intro hni; exact (hni (Finset.mem_range.mpr hm0)).elim
        rw [hsum1] at hcoeff
        exact one_ne_zero hcoeff
      have hdeg : P.natDegree ≤ 2 ^ (m - 1) := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [Polynomial.natDegree_X_pow]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hsub_roots : Ker ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
        simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
        exact (Finset.mem_filter.mp hz).2
      exact le_trans (Finset.card_le_card hsub_roots)
        (le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hdeg))
    have hq_eq : Fintype.card F = 2 * 2 ^ (m - 1) := by
      rw [card_F_eq_two_pow (F := F)]
      change 2 ^ m = 2 * 2 ^ (m - 1)
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
    have hImg_eq : Img = Ker := Finset.eq_of_subset_of_card_le hImg_sub (by omega)
    have hγ_ker : γ ∈ Ker := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ⟩, htr0⟩
    rw [← hImg_eq] at hγ_ker
    rcases Finset.mem_image.mp hγ_ker with ⟨y, hy, rfl⟩
    exact ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩

/-! ### Helper: `ker T` where `T(x) = x + x^q + x^(q^2)` and Theorem 7 (`rank_2`) -/

@[expose] def kerT (F K : Type) [Field F] [Fintype F] [CharP F 2] [Field K] [Fintype K]
    [Algebra F K] : Submodule F K :=
  LinearMap.ker (relTr F K 3 1)

lemma mem_kerT {x : K} :
    x ∈ kerT F K ↔ x + x ^ Fintype.card F + x ^ (Fintype.card F ^ 2) = 0 := by
  change (∑ i ∈ Finset.range 3, x ^ (Fintype.card F ^ (1 * i))) = 0 ↔ _
  simp [Finset.sum_range_succ, add_assoc]

lemma kerT_le_subF3 : kerT F K ≤ subF F K 3 := by
  intro x hx
  rw [mem_kerT] at hx
  rw [mem_subF]
  have hq := congrArg (· ^ Fintype.card F) hx
  rw [zero_pow (card_F_pos (F := F)).ne', pow_card_add (F := F), pow_card_add (F := F)] at hq
  have hp1 : (x ^ Fintype.card F) ^ Fintype.card F = x ^ (Fintype.card F ^ 2) := by
    rw [← pow_mul, sq]
  have hp2 : (x ^ (Fintype.card F ^ 2)) ^ Fintype.card F = x ^ (Fintype.card F ^ 3) := by
    rw [← pow_mul, ← pow_succ]
  rw [hp1, hp2] at hq
  have hsum : (x + x ^ Fintype.card F + x ^ (Fintype.card F ^ 2)) +
      (x ^ Fintype.card F + x ^ (Fintype.card F ^ 2) + x ^ (Fintype.card F ^ 3)) = 0 := by
    rw [hx, hq, add_zero]
  have hcancel : x + x ^ (Fintype.card F ^ 3) = 0 := by
    calc x + x ^ (Fintype.card F ^ 3)
        = x + x ^ (Fintype.card F ^ 3) +
            ((x ^ Fintype.card F + x ^ Fintype.card F) +
             (x ^ (Fintype.card F ^ 2) + x ^ (Fintype.card F ^ 2))) := by
          rw [add_self_K F, add_self_K F, add_zero, add_zero]
      _ = (x + x ^ Fintype.card F + x ^ (Fintype.card F ^ 2)) +
            (x ^ Fintype.card F + x ^ (Fintype.card F ^ 2) + x ^ (Fintype.card F ^ 3)) := by ring
      _ = 0 := hsum
  exact ((add_eq_zero_iff_eq_K F x _).mp hcancel).symm

lemma finrank_kerT (h3n : 3 ∣ Module.finrank F K) :
    Module.finrank F (kerT F K) = 2 := by
  set T : subF F K 3 →ₗ[F] subF F K 1 :=
    { toFun := fun x => ⟨x.1 + x.1 ^ Fintype.card F + x.1 ^ (Fintype.card F ^ 2), by
        rw [mem_subF, pow_one, pow_card_add (F := F), pow_card_add (F := F)]
        have hp1 : (x.1 ^ Fintype.card F) ^ Fintype.card F = x.1 ^ (Fintype.card F ^ 2) := by
          rw [← pow_mul, sq]
        have hp2 : (x.1 ^ (Fintype.card F ^ 2)) ^ Fintype.card F = x.1 ^ (Fintype.card F ^ 3) := by
          rw [← pow_mul, ← pow_succ]
        have hx3 : x.1 ^ (Fintype.card F ^ 3) = x.1 := mem_subF.mp x.2
        rw [hp1, hp2, hx3]; ring⟩
      map_add' := fun x y => Subtype.ext (by
        simp only [Submodule.coe_add]
        have h1 := pow_card_add (F := F) x.1 y.1
        have h2 := pow_q_add (F := F) 2 x.1 y.1
        rw [h1, h2]; ring)
      map_smul' := fun c x => Subtype.ext (by
        show (c • x.1) + (c • x.1) ^ Fintype.card F + (c • x.1) ^ (Fintype.card F ^ 2) =
          c • (x.1 + x.1 ^ Fintype.card F + x.1 ^ (Fintype.card F ^ 2))
        have h1 := pow_q_smul (F := F) 1 c x.1; simp only [pow_one] at h1
        have h2 := pow_q_smul (F := F) 2 c x.1
        rw [h1, h2, smul_add, smul_add]) }
  have hT_surj : Function.Surjective T := by
    intro ⟨y, hy⟩
    refine ⟨⟨y, subF_le_of_dvd (one_dvd 3) hy⟩, Subtype.ext ?_⟩
    have hyq : y ^ Fintype.card F = y := by rw [mem_subF, pow_one] at hy; exact hy
    have hyq2 : y ^ (Fintype.card F ^ 2) = y := by rw [sq, pow_mul, hyq, hyq]
    change y + y ^ Fintype.card F + y ^ (Fintype.card F ^ 2) = y
    rw [hyq, hyq2, add_self_K F, zero_add]
  have hker_eq : Module.finrank F (LinearMap.ker T) = Module.finrank F (kerT F K) := by
    let e : LinearMap.ker T ≃ₗ[F] kerT F K :=
      { toFun := fun x => ⟨x.1.1, mem_kerT.mpr (congrArg Subtype.val x.2)⟩
        invFun := fun x => ⟨⟨x.1, kerT_le_subF3 x.2⟩, Subtype.ext (mem_kerT.mp x.2)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [LinearMap.range_eq_top.mpr hT_surj, finrank_top,
    finrank_subF_of_dvd (by decide) (one_dvd _), finrank_subF_of_dvd (by decide) h3n, hker_eq] at hrn
  omega

set_option maxHeartbeats 600000 in
/-- Theorem 7 (`rank_2` in arXiv:2612.46533). -/
lemma perm_rank_two_trace_ker_iff_proof
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (h3n : 3 ∣ Module.finrank F K) (h3k : ¬ 3 ∣ k)
    (α β lam : K) (hlam : lam ≠ 0)
    (hα3 : α ^ (Fintype.card F ^ 3) = α)
    (hβ3 : β ^ (Fintype.card F ^ 3) = β)
    (hαβ : (α ^ Fintype.card F + β) ^ Fintype.card F = α ^ Fintype.card F + β)
    (hauto : α ^ 2 + α * (β + β ^ Fintype.card F + β ^ (Fintype.card F ^ 2)) +
      β ^ (Fintype.card F + 1) ≠ 0) :
    Function.Bijective (fun x : K =>
      let q := Fintype.card F
      let n := Module.finrank F K
      let τ := ∑ i ∈ Finset.range (n / 3), (lam ^ (q ^ k + 1))⁻¹ ^ (q ^ (3 * i)) *
        (x ^ (q ^ k + 1)) ^ (q ^ (3 * i))
      let w := τ + τ ^ (q ^ (2 * k))
      x + lam * (α * w + β * w ^ q)) ↔
      (Even (Module.finrank F K) ∧
        (β + β ^ Fintype.card F + β ^ (Fintype.card F ^ 2)) ≠ 0 ∧
        (∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F)),
          ((β ^ (Fintype.card F + 1) + (β ^ (Fintype.card F + 1)) ^ Fintype.card F +
            (β ^ (Fintype.card F + 1)) ^ (Fintype.card F ^ 2)) *
            (β + β ^ Fintype.card F + β ^ (Fintype.card F ^ 2))⁻¹ ^ 2) ^ (2 ^ j)) = 1) ∨
      (Odd (Module.finrank F K) ∧ β = 0) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  set e := q ^ k + 1
  set d := Nat.gcd k n
  set Tβ := β + β ^ q + β ^ (q ^ 2)
  set C := α ^ 2 + α * Tβ + β ^ (q + 1)
  set s := α ^ q + β
  have hs_sub : s ∈ subF F K 1 := by rw [mem_subF, pow_one]; exact hαβ
  have hs_q : s ^ q = s := hαβ
  have hβ_q3 : β ^ (q ^ 3) = β := hβ3
  have hα_q3 : α ^ (q ^ 3) = α := hα3
  have hq_add : ∀ i (x y : K), (x + y) ^ (q ^ i) = x ^ (q ^ i) + y ^ (q ^ i) := pow_q_add (F := F)
  have hq1_add : ∀ (x y : K), (x + y) ^ q = x ^ q + y ^ q := pow_card_add (F := F)
  have hαq_s : α ^ q = s + β := by
    calc α ^ q = (α ^ q + β) + β := by rw [add_assoc, add_self_K F, add_zero]
      _ = s + β := rfl
  have hα2_s : α ^ (q ^ 2) = s + β ^ q := by
    have h1 : (α ^ q) ^ q = (s + β) ^ q := congrArg (· ^ q) hαq_s
    rw [← pow_mul, ← sq, hq1_add, hs_q] at h1
    exact h1
  have hα_s : α = s + β ^ (q ^ 2) := by
    have h1 : (α ^ (q ^ 2)) ^ q = (s + β ^ q) ^ q := congrArg (· ^ q) hα2_s
    rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hα_q3, hq1_add, hs_q, ← pow_mul, ← sq] at h1
    exact h1
  -- Helpful powers in `subF F K 3` when `3 ∤ k`: `{k % 3, (2*k) % 3} = {1, 2}`.
  have hpow3_mod : ∀ z : K, z ∈ subF F K 3 → ∀ a b : ℕ, a % 3 = b % 3 → z ^ (q ^ a) = z ^ (q ^ b) := by
    intro z hz a b hab
    have hred : ∀ t : ℕ, z ^ (q ^ t) = z ^ (q ^ (t % 3)) := by
      intro t
      have hdiv : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
      conv_lhs => rw [hdiv, pow_add, pow_mul, pow_q_mul_of_mem_subF hz]
    rw [hred a, hred b, hab]
  have hT_k : ∀ z : K, z ∈ subF F K 3 → z + z ^ (q ^ k) + z ^ (q ^ (2 * k)) = z + z ^ q + z ^ (q ^ 2) := by
    intro z hz
    have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · rw [hpow3_mod z hz k 1 h1, hpow3_mod z hz (2 * k) 2 (by omega), pow_one]
    · rw [hpow3_mod z hz k 2 h2, hpow3_mod z hz (2 * k) 1 (by omega), pow_one]; ring
  have hT_2k : ∀ z : K, z ∈ subF F K 3 → z + z ^ (q ^ (2 * k)) + z ^ (q ^ (4 * k)) = z + z ^ q + z ^ (q ^ 2) := by
    intro z hz
    have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · rw [hpow3_mod z hz (2 * k) 2 (by omega), hpow3_mod z hz (4 * k) 1 (by omega), pow_one]; ring
    · rw [hpow3_mod z hz (2 * k) 1 (by omega), hpow3_mod z hz (4 * k) 2 (by omega), pow_one]
  have hN_k : ∀ z : K, z ∈ subF F K 3 → z ^ (q ^ (2 * k) + q ^ k + 1) = z ^ (q ^ 2 + q + 1) := by
    intro z hz
    have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
    simp only [pow_add, pow_one]
    rcases hmod with h1 | h2
    · rw [hpow3_mod z hz k 1 h1, hpow3_mod z hz (2 * k) 2 (by omega), pow_one]
    · rw [hpow3_mod z hz k 2 h2, hpow3_mod z hz (2 * k) 1 (by omega), pow_one]; ring
  have hN_sub1 : ∀ z : K, z ∈ subF F K 3 → z ^ (q ^ 2 + q + 1) ∈ subF F K 1 := by
    intro z hz
    rw [mem_subF, pow_one]
    have : (z ^ (q ^ 2 + q + 1)) ^ q = z ^ (q ^ 3) * z ^ (q ^ 2) * z ^ q := by
      simp only [pow_add, pow_one, mul_pow, ← pow_mul]
      rw [show q ^ 2 * q = q ^ 3 by ring, show q * q = q ^ 2 by ring]
    rw [this, hz, pow_add, pow_add, pow_one]; ring
  -- Define `P : K →ₗ[F] K`, `P(w) = α * w + β * w^q`.
  let P : K →ₗ[F] K :=
    { toFun := fun w => α * w + β * w ^ q
      map_add' := fun x y => by
        have h1 := pow_q_add (F := F) 1 x y; simp only [pow_one] at h1
        rw [h1]; ring
      map_smul' := fun c x => by
        have h1 := pow_q_smul (F := F) 1 c x; simp only [pow_one] at h1
        rw [h1, smul_add, mul_smul_comm, mul_smul_comm]; rfl }
  have hP_maps_kerT : ∀ u ∈ kerT F K, P u ∈ kerT F K := by
    intro u hu
    have hu3 : u ∈ subF F K 3 := kerT_le_subF3 hu
    have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
    rw [mem_kerT]
    change (α * u + β * u ^ q) + (α * u + β * u ^ q) ^ q + (α * u + β * u ^ q) ^ (q ^ 2) = 0
    have hq1 : (α * u + β * u ^ q) ^ q = α ^ q * u ^ q + β ^ q * u ^ (q ^ 2) := by
      rw [hq1_add, mul_pow, mul_pow, ← pow_mul, ← sq]
    have hq2 : (α * u + β * u ^ q) ^ (q ^ 2) = α ^ (q ^ 2) * u ^ (q ^ 2) + β ^ (q ^ 2) * u := by
      rw [hq_add 2, mul_pow, mul_pow, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hu3]
    rw [hq1, hq2, hα2_s, hαq_s, hα_s]
    calc (s + β ^ (q ^ 2)) * u + β * u ^ q +
          ((s + β) * u ^ q + β ^ q * u ^ (q ^ 2)) +
          ((s + β ^ q) * u ^ (q ^ 2) + β ^ (q ^ 2) * u)
        = s * (u + u ^ q + u ^ (q ^ 2)) +
          ((β * u ^ q + β * u ^ q) + (β ^ q * u ^ (q ^ 2) + β ^ q * u ^ (q ^ 2)) +
           (β ^ (q ^ 2) * u + β ^ (q ^ 2) * u)) := by ring
      _ = 0 := by simp only [huT, mul_zero, add_self_K F]
  -- Cayley–Hamilton identity: `P(P(u)) = Tβ * P(u) + C * u` for all `u ∈ ker T`!
  have hP_CH : ∀ u ∈ kerT F K, P (P u) = Tβ * P u + C * u := by
    intro u hu
    have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
    have huq2 : u ^ (q ^ 2) = u + u ^ q := by
      calc u ^ (q ^ 2) = (u + u ^ q + u ^ (q ^ 2)) + (u + u ^ q) := by
            rw [add_comm (u + u ^ q) (u ^ (q ^ 2)), add_assoc, add_self_K F, add_zero]
        _ = u + u ^ q := by rw [huT, zero_add]
    have hPuq : (P u) ^ q = α ^ q * u ^ q + β ^ q * (u + u ^ q) := by
      change (α * u + β * u ^ q) ^ q = _
      rw [hq1_add, mul_pow, mul_pow, ← pow_mul, ← sq, huq2]
    have hsum_coeff : α + α ^ q + β ^ q = Tβ := by
      rw [hαq_s, hα_s]
      calc s + β ^ (q ^ 2) + (s + β) + β ^ q = (s + s) + (β + β ^ q + β ^ (q ^ 2)) := by ring
        _ = Tβ := by rw [add_self_K F, zero_add]
    change α * P u + β * (P u) ^ q = Tβ * (α * u + β * u ^ q) + (α ^ 2 + α * Tβ + β ^ (q + 1)) * u
    rw [hPuq]
    change α * (α * u + β * u ^ q) + β * (α ^ q * u ^ q + β ^ q * (u + u ^ q)) = _
    have hβq1 : β * β ^ q = β ^ (q + 1) := by rw [pow_succ, mul_comm]
    calc α * (α * u + β * u ^ q) + β * (α ^ q * u ^ q + β ^ q * (u + u ^ q))
        = (α ^ 2 + β * β ^ q) * u + (α + α ^ q + β ^ q) * β * u ^ q := by ring
      _ = (α ^ 2 + β ^ (q + 1)) * u + Tβ * β * u ^ q := by rw [hβq1, hsum_coeff]
      _ = (α ^ 2 + β ^ (q + 1)) * u + Tβ * β * u ^ q + (Tβ * α * u + Tβ * α * u) := by
          rw [add_self_K F, add_zero]
      _ = Tβ * (α * u + β * u ^ q) + (α ^ 2 + α * Tβ + β ^ (q + 1)) * u := by ring
  have hC_formula : C = s ^ 2 + s * Tβ + (β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) := by
    have h1 : (β ^ (q + 1)) ^ q = β ^ (q ^ 2) * β ^ q := by
      rw [pow_succ, mul_pow, ← pow_mul, sq]
    have h2 : (β ^ (q + 1)) ^ (q ^ 2) = β * β ^ (q ^ 2) := by
      rw [pow_succ, mul_pow, ← pow_mul, show q * q ^ 2 = q ^ 3 by ring, hβ_q3]
    have hsq : (s + β ^ (q ^ 2)) ^ 2 = s ^ 2 + (β ^ (q ^ 2)) ^ 2 := by
      rw [add_sq, two_mul, add_self_K F, zero_mul, add_zero]
    change α ^ 2 + α * (β + β ^ q + β ^ (q ^ 2)) + β ^ (q + 1) = _
    rw [hα_s, hsq, h1, h2]
    calc s ^ 2 + (β ^ (q ^ 2)) ^ 2 + (s + β ^ (q ^ 2)) * (β + β ^ q + β ^ (q ^ 2)) + β ^ (q + 1)
        = s ^ 2 + s * (β + β ^ q + β ^ (q ^ 2)) +
          (β ^ (q + 1) + β ^ (q ^ 2) * β ^ q + β * β ^ (q ^ 2)) +
          ((β ^ (q ^ 2)) ^ 2 + (β ^ (q ^ 2)) ^ 2) := by ring
      _ = s ^ 2 + s * Tβ + (β ^ (q + 1) + β ^ (q ^ 2) * β ^ q + β * β ^ (q ^ 2)) := by
          rw [add_self_K F, add_zero]
  have hTβ_sub1 : Tβ ∈ subF F K 1 := by
    rw [mem_subF, pow_one]
    change (β + β ^ q + β ^ (q ^ 2)) ^ q = β + β ^ q + β ^ (q ^ 2)
    rw [hq1_add, hq1_add, ← pow_mul, ← sq, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hβ_q3]; ring
  have hTβq1_sub1 : (β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) ∈ subF F K 1 := by
    have hb3 : (β ^ (q + 1)) ^ (q ^ 3) = β ^ (q + 1) := subF_pow_mem hβ_q3 _
    rw [mem_subF, pow_one]
    change (β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) ^ q = _
    rw [hq1_add, hq1_add]
    have hp1 : ((β ^ (q + 1)) ^ q) ^ q = (β ^ (q + 1)) ^ (q ^ 2) := by rw [← pow_mul, sq]
    have hp2 : ((β ^ (q + 1)) ^ (q ^ 2)) ^ q = β ^ (q + 1) := by rw [← pow_mul, ← pow_succ, hb3]
    rw [hp1, hp2]; ring
  have hC_sub1 : C ∈ subF F K 1 := by
    rw [hC_formula]
    exact Submodule.add_mem _ (Submodule.add_mem _ (subF_pow_mem hs_sub 2) (subF_mul_mem hs_sub hTβ_sub1)) hTβq1_sub1
  -- `P` restricts to an `F`-automorphism of `ker T` (since `C ≠ 0`).
  have hP_inj_kerT : ∀ u ∈ kerT F K, P u = 0 → u = 0 := by
    intro u hu hPu
    have hch := hP_CH u hu
    rw [hPu, map_zero, mul_zero, zero_add] at hch
    exact (mul_eq_zero.mp hch.symm).resolve_left hauto
  have hP_bij_kerT : ∀ u ∈ kerT F K, ∃! w ∈ kerT F K, P w = u := by
    let P_res : kerT F K →ₗ[F] kerT F K :=
      { toFun := fun u => ⟨P u.1, hP_maps_kerT u.1 u.2⟩
        map_add' := fun x y => Subtype.ext (map_add P x.1 y.1)
        map_smul' := fun c x => Subtype.ext (map_smul P c x.1) }
    have hinj : Function.Injective P_res := by
      rw [injective_iff_map_eq_zero]
      intro u hu; exact Subtype.ext (hP_inj_kerT u.1 u.2 (congrArg Subtype.val hu))
    have hbij : Function.Bijective P_res := (Finite.injective_iff_bijective).mp hinj
    intro u hu
    obtain ⟨⟨w, hw⟩, hPw⟩ := hbij.2 ⟨u, hu⟩
    refine ⟨w, ⟨hw, congrArg Subtype.val hPw⟩, fun w' ⟨hw', hPw'⟩ => ?_⟩
    have hPw_val : P w = u := congrArg Subtype.val hPw
    have hdiff : P (w' + w) = 0 := by rw [map_add, hPw', hPw_val, add_self_K F]
    exact (add_eq_zero_iff_eq_K F w' w).mp (hP_inj_kerT _ (Submodule.add_mem _ hw' hw) hdiff)
  -- Define the `F`-linear map `L` matching the theorem statement.
  let L : K →ₗ[F] K :=
    { toFun := fun x =>
        let τ := trSum F K 3 ((lam ^ e)⁻¹ * x)
        lam * P (τ + τ ^ (q ^ (2 * k)))
      map_add' := fun x y => by
        dsimp only
        rw [mul_add, map_add (trSum F K 3), hq_add,
          show trSum F K 3 ((lam ^ e)⁻¹ * x) + trSum F K 3 ((lam ^ e)⁻¹ * y) +
            ((trSum F K 3 ((lam ^ e)⁻¹ * x)) ^ (q ^ (2 * k)) +
             (trSum F K 3 ((lam ^ e)⁻¹ * y)) ^ (q ^ (2 * k))) =
            (trSum F K 3 ((lam ^ e)⁻¹ * x) + (trSum F K 3 ((lam ^ e)⁻¹ * x)) ^ (q ^ (2 * k))) +
            (trSum F K 3 ((lam ^ e)⁻¹ * y) + (trSum F K 3 ((lam ^ e)⁻¹ * y)) ^ (q ^ (2 * k))) by ring,
          map_add, mul_add]
      map_smul' := fun c x => by
        dsimp only
        rw [mul_smul_comm, map_smul, pow_q_smul (F := F), ← smul_add, map_smul, mul_smul_comm]; rfl }
  have hfn_eq : (fun x : K =>
      let τ := ∑ i ∈ Finset.range (n / 3), (lam ^ (q ^ k + 1))⁻¹ ^ (q ^ (3 * i)) *
        (x ^ (q ^ k + 1)) ^ (q ^ (3 * i))
      let w := τ + τ ^ (q ^ (2 * k))
      x + lam * (α * w + β * w ^ q)) =
      (fun x : K => (LinearMap.id : K →ₗ[F] K) x + L (x ^ e)) := by
    funext x
    have hτ : (∑ i ∈ Finset.range (n / 3), (lam ^ e)⁻¹ ^ (q ^ (3 * i)) * (x ^ e) ^ (q ^ (3 * i))) =
        trSum F K 3 ((lam ^ e)⁻¹ * x ^ e) := by
      rw [trSum_apply]
      apply Finset.sum_congr rfl; intro i _; rw [mul_pow]
    dsimp only [L, P, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hτ]
  rw [hfn_eq]
  -- Compute `range L = lam * ker T` and `orth (ker L) = lam^(-e) * ker T`.
  have hτ_diff_mem : ∀ τ ∈ subF F K 3, τ + τ ^ (q ^ (2 * k)) ∈ kerT F K := by
    intro τ hτ
    rw [mem_kerT, ← hT_2k _ (Submodule.add_mem _ hτ (subF_pow_mem hτ _))]
    have h1 := pow_q_add (F := F) (2 * k) τ (τ ^ (q ^ (2 * k)))
    have h2 := pow_q_add (F := F) (4 * k) τ (τ ^ (q ^ (2 * k)))
    rw [h1, h2, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
    have h6k : τ ^ (q ^ (2 * k + 4 * k)) = τ := by
      rw [hpow3_mod τ hτ (2 * k + 4 * k) 0 (by omega), pow_zero, pow_one]
    have h4k : 2 * k + 2 * k = 4 * k := by ring
    rw [h4k, h6k]
    calc τ + τ ^ (q ^ (2 * k)) + (τ ^ (q ^ (2 * k)) + τ ^ (q ^ (4 * k))) + (τ ^ (q ^ (4 * k)) + τ)
        = (τ + τ) + (τ ^ (q ^ (2 * k)) + τ ^ (q ^ (2 * k))) +
          (τ ^ (q ^ (4 * k)) + τ ^ (q ^ (4 * k))) := by ring
      _ = 0 := by simp only [add_self_K F]
  have himL : LinearMap.range L = (kerT F K).map (LinearMap.mulLeft F lam) := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨P (trSum F K 3 ((lam ^ e)⁻¹ * x) + (trSum F K 3 ((lam ^ e)⁻¹ * x)) ^ (q ^ (2 * k))),
        hP_maps_kerT _ (hτ_diff_mem _ (trSum_mem_subF (by decide) h3n _)), rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨w, ⟨hw_ker, hPw⟩, _⟩ := hP_bij_kerT u hu
      have hw3 : w ∈ subF F K 3 := kerT_le_subF3 hw_ker
      -- Pick `τ ∈ subF F K 3` with `τ + τ^(q^(2k)) = w`!
      -- Notice `w = τ + τ^(q^(2k))` is solved by `τ = w^(q^(2k))`? Let's check!
      -- `w^(q^(2k)) + w^(q^(4k)) = w + T(w) = w + 0 = w`!!
      have hτ_eq : w ^ (q ^ (2 * k)) + (w ^ (q ^ (2 * k))) ^ (q ^ (2 * k)) = w := by
        rw [← pow_mul, ← pow_add, show 2 * k + 2 * k = 4 * k by ring]
        have hT0 : w + w ^ (q ^ (2 * k)) + w ^ (q ^ (4 * k)) = 0 := by
          rw [hT_2k w hw3]; exact mem_kerT.mp hw_ker
        calc w ^ (q ^ (2 * k)) + w ^ (q ^ (4 * k))
            = (w + w ^ (q ^ (2 * k)) + w ^ (q ^ (4 * k))) + w := by
                rw [add_assoc w, add_comm w, add_assoc, add_self_K F, add_zero]
          _ = w := by rw [hT0, zero_add]
      have hτ_in : w ^ (q ^ (2 * k)) ∈ LinearMap.range (trSum F K 3) := by
        rw [range_trSum (by decide) h3n]; exact subF_pow_mem hw3 _
      rcases hτ_in with ⟨y, hy⟩
      refine ⟨lam ^ e * y, ?_⟩
      change lam * P (trSum F K 3 ((lam ^ e)⁻¹ * (lam ^ e * y)) +
        (trSum F K 3 ((lam ^ e)⁻¹ * (lam ^ e * y))) ^ (q ^ (2 * k))) = lam * u
      rw [inv_mul_cancel_left₀ (pow_ne_zero e hlam), hy, hτ_eq, hPw]
  have hfinrank_mul : ∀ (a : K), a ≠ 0 → ∀ (U : Submodule F K),
      Module.finrank F (U.map (LinearMap.mulLeft F a)) = Module.finrank F U := fun a ha U =>
    (Submodule.equivMapOfInjective (LinearMap.mulLeft F a) (mul_right_injective₀ ha) U).finrank_eq.symm
  have horth_kerL : orth F K (LinearMap.ker L) = (kerT F K).map (LinearMap.mulLeft F (lam ^ e)⁻¹) := by
    have hle : (kerT F K).map (LinearMap.mulLeft F (lam ^ e)⁻¹) ≤ orth F K (LinearMap.ker L) := by
      rintro _ ⟨u, hu, rfl⟩ v hv
      change lam * P (trSum F K 3 ((lam ^ e)⁻¹ * v) + (trSum F K 3 ((lam ^ e)⁻¹ * v)) ^ (q ^ (2 * k))) = 0 at hv
      have hP0 := (mul_eq_zero.mp hv).resolve_left hlam
      have hdiff0 := hP_inj_kerT _ (hτ_diff_mem _ (trSum_mem_subF (by decide) h3n _)) hP0
      have hτ_mem3 : trSum F K 3 ((lam ^ e)⁻¹ * v) ∈ subF F K 3 := trSum_mem_subF (by decide) h3n _
      have hτ_mem1 : trSum F K 3 ((lam ^ e)⁻¹ * v) ∈ subF F K 1 := by
        have h2k : (trSum F K 3 ((lam ^ e)⁻¹ * v)) ^ (q ^ (2 * k)) = trSum F K 3 ((lam ^ e)⁻¹ * v) :=
          ((add_eq_zero_iff_eq_K F _ _).mp hdiff0).symm
        have hgcd1 : Nat.gcd (2 * k) 3 = 1 := by
          have h3p : Nat.Prime 3 := by decide
          exact (h3p.coprime_iff_not_dvd.mpr (by omega)).symm
        have hmem : trSum F K 3 ((lam ^ e)⁻¹ * v) ∈ subF F K (Nat.gcd (2 * k) 3) := by
          rw [← subF_inf_eq_gcd]; exact ⟨h2k, hτ_mem3⟩
        rwa [hgcd1] at hmem
      have hu3 : u ∈ subF F K 3 := kerT_le_subF3 hu
      rw [← relTr_trSum (m := 1) (r := 3) (by decide) (one_dvd 3) h3n]
      simp only [LinearMap.mulLeft_apply]
      have hcomm : v * ((lam ^ e)⁻¹ * u) = u * ((lam ^ e)⁻¹ * v) := by ring
      rw [hcomm, trSum_mul_left_of_mem_subF hu3]
      obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp hτ_mem1
      rw [← hc, mul_comm u, ← Algebra.smul_def, map_smul]
      have hu0 : relTr F K 3 1 u = 0 := hu
      rw [hu0, smul_zero]
    symm
    apply Submodule.eq_of_le_of_finrank_eq hle
    have h1 := finrank_orth (F := F) (K := K) (LinearMap.ker L)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    rw [himL, hfinrank_mul lam hlam (kerT F K), finrank_kerT h3n] at h2
    rw [hfinrank_mul (lam ^ e)⁻¹ (inv_ne_zero (pow_ne_zero e hlam)) (kerT F K), finrank_kerT h3n]
    omega
  -- Key property of `u^(-e)` on `ker T \ {0}`: `u^(-e) ∈ ker T`.
  have hu_inv_e_kerT : ∀ u ∈ kerT F K, u ≠ 0 → (u ^ e)⁻¹ ∈ kerT F K := by
    intro u hu hu0
    have hu3 : u ∈ subF F K 3 := kerT_le_subF3 hu
    have hNu : u ^ (q ^ (2 * k) + q ^ k + 1) = u ^ (q ^ 2 + q + 1) := hN_k u hu3
    have hNu_sub1 : u ^ (q ^ 2 + q + 1) ∈ subF F K 1 := hN_sub1 u hu3
    have heq : (u ^ e)⁻¹ = (u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ (2 * k)) := by
      have hmul : u ^ (q ^ 2 + q + 1) = u ^ (q ^ (2 * k)) * u ^ e := by
        rw [← hNu, pow_add, pow_add, pow_one]; simp only [e, pow_succ, mul_assoc]
      have hN0 : u ^ (q ^ 2 + q + 1) ≠ 0 := pow_ne_zero _ hu0
      have he0 : u ^ e ≠ 0 := pow_ne_zero _ hu0
      apply mul_left_cancel₀ hN0
      apply mul_right_cancel₀ he0
      calc u ^ (q ^ 2 + q + 1) * (u ^ e)⁻¹ * u ^ e
          = u ^ (q ^ 2 + q + 1) := by rw [mul_assoc, inv_mul_cancel₀ he0, mul_one]
        _ = u ^ (q ^ (2 * k)) * u ^ e := hmul
        _ = u ^ (q ^ 2 + q + 1) * ((u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ (2 * k))) * u ^ e := by
            rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
    rw [heq]
    obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp (subF_inv_mem hNu_sub1)
    rw [← hc, ← Algebra.smul_def]
    apply Submodule.smul_mem (kerT F K) c
    rw [mem_kerT]
    have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
    have hpow := congrArg (· ^ (q ^ (2 * k))) huT
    rw [zero_pow (pow_ne_zero _ (card_F_pos (F := F)).ne'),
      pow_q_add (F := F), pow_q_add (F := F)] at hpow
    have h1 : (u ^ q) ^ (q ^ (2 * k)) = (u ^ (q ^ (2 * k))) ^ q := by
      rw [← pow_mul, mul_comm, pow_mul]
    have h2 : (u ^ (q ^ 2)) ^ (q ^ (2 * k)) = (u ^ (q ^ (2 * k))) ^ (q ^ 2) := by
      rw [← pow_mul, mul_comm, pow_mul]
    rwa [h1, h2] at hpow
  -- Compute `B_{id, L}(lam * u, (lam * u)^(-e))` in terms of `T(P⁻¹(u) * u)`.
  have hB_calc : ∀ u ∈ kerT F K, u ≠ 0 → ∀ w ∈ kerT F K, P w = u →
      ∀ γ : K, L γ = lam * u →
      trSum F K 1 (γ * ((lam * u) ^ e)⁻¹) =
        (u ^ (q ^ 2 + q + 1))⁻¹ * (w * u + (w * u) ^ q + (w * u) ^ (q ^ 2)) := by
    intro u hu hu0 w hw hPw γ hγ
    have hu3 : u ∈ subF F K 3 := kerT_le_subF3 hu
    have hw3 : w ∈ subF F K 3 := kerT_le_subF3 hw
    set τ := trSum F K 3 ((lam ^ e)⁻¹ * γ)
    have hτ3 : τ ∈ subF F K 3 := trSum_mem_subF (by decide) h3n _
    have hLγ : lam * P (τ + τ ^ (q ^ (2 * k))) = lam * u := hγ
    have hPτ : P (τ + τ ^ (q ^ (2 * k))) = P w := by
      rw [hPw]; exact mul_left_cancel₀ hlam hLγ
    have hw_eq : τ + τ ^ (q ^ (2 * k)) = w := by
      have h0 : P ((τ + τ ^ (q ^ (2 * k))) + w) = 0 := by rw [map_add, hPτ, add_self_K F]
      exact (add_eq_zero_iff_eq_K F _ _).mp
        (hP_inj_kerT _ (Submodule.add_mem _ (hτ_diff_mem τ hτ3) hw) h0)
    -- Therefore `w^(q^(2k)) = τ^(q^(2k)) + τ^(q^(4k)) = τ + T(τ)`!
    have hTτ : τ + τ ^ (q ^ (2 * k)) + τ ^ (q ^ (4 * k)) = τ + τ ^ q + τ ^ (q ^ 2) := hT_2k τ hτ3
    have hw2k : w ^ (q ^ (2 * k)) = τ + (τ + τ ^ q + τ ^ (q ^ 2)) := by
      rw [← hw_eq, pow_q_add (F := F), ← pow_mul, ← pow_add, show 2 * k + 2 * k = 4 * k by ring, ← hTτ]
      calc τ ^ (q ^ (2 * k)) + τ ^ (q ^ (4 * k))
          = (τ + τ) + τ ^ (q ^ (2 * k)) + τ ^ (q ^ (4 * k)) := by rw [add_self_K F, zero_add]
        _ = τ + (τ + τ ^ (q ^ (2 * k)) + τ ^ (q ^ (4 * k))) := by ring
    -- Compute `trSum 1 (γ * ((lam * u)^e)⁻¹) = relTr 3 1 (τ * u^(-e))`.
    have hue_ker : (u ^ e)⁻¹ ∈ kerT F K := hu_inv_e_kerT u hu hu0
    have hue3 : (u ^ e)⁻¹ ∈ subF F K 3 := kerT_le_subF3 hue_ker
    have h1 : trSum F K 1 (γ * ((lam * u) ^ e)⁻¹) = relTr F K 3 1 (τ * (u ^ e)⁻¹) := by
      rw [← relTr_trSum (m := 1) (r := 3) (by decide) (one_dvd 3) h3n,
        mul_pow, mul_inv,
        show γ * ((lam ^ e)⁻¹ * (u ^ e)⁻¹) = (u ^ e)⁻¹ * ((lam ^ e)⁻¹ * γ) by ring,
        trSum_mul_left_of_mem_subF hue3, mul_comm]
    rw [h1]
    have hNu_sub1 : u ^ (q ^ 2 + q + 1) ∈ subF F K 1 := hN_sub1 u hu3
    have heq_ue : (u ^ e)⁻¹ = (u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ (2 * k)) := by
      have hNu := hN_k u hu3
      have hmul : u ^ (q ^ 2 + q + 1) = u ^ (q ^ (2 * k)) * u ^ e := by
        rw [← hNu, pow_add, pow_add, pow_one]; simp only [e, pow_succ, mul_assoc]
      have hN0 : u ^ (q ^ 2 + q + 1) ≠ 0 := pow_ne_zero _ hu0
      have he0 : u ^ e ≠ 0 := pow_ne_zero _ hu0
      apply mul_left_cancel₀ hN0
      apply mul_right_cancel₀ he0
      calc u ^ (q ^ 2 + q + 1) * (u ^ e)⁻¹ * u ^ e
          = u ^ (q ^ 2 + q + 1) := by rw [mul_assoc, inv_mul_cancel₀ he0, mul_one]
        _ = u ^ (q ^ (2 * k)) * u ^ e := hmul
        _ = u ^ (q ^ 2 + q + 1) * ((u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ (2 * k))) * u ^ e := by
            rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
    rw [heq_ue]
    obtain ⟨cN, hcN⟩ := (mem_subF_one_iff _).mp (subF_inv_mem hNu_sub1)
    rw [mul_left_comm, ← hcN, ← Algebra.smul_def, map_smul, Algebra.smul_def, hcN]
    congr 1
    -- Show `relTr 3 1 (τ * u^(q^(2k))) = relTr 3 1 (w * u)`.
    have hTτ_sub1 : (τ + τ ^ q + τ ^ (q ^ 2)) ∈ subF F K 1 := by
      rw [mem_subF, pow_one]
      change (τ + τ ^ q + τ ^ (q ^ 2)) ^ q = τ + τ ^ q + τ ^ (q ^ 2)
      rw [hq1_add, hq1_add, ← pow_mul, ← sq, ← pow_mul, show q ^ 2 * q = q ^ 3 by ring, hτ3]; ring
    have hu2k_ker : u ^ (q ^ (2 * k)) ∈ kerT F K := by
      rw [mem_kerT]
      have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
      have hpow := congrArg (· ^ (q ^ (2 * k))) huT
      rw [zero_pow (pow_ne_zero _ (card_F_pos (F := F)).ne'),
        pow_q_add (F := F), pow_q_add (F := F)] at hpow
      have hp1 : (u ^ q) ^ (q ^ (2 * k)) = (u ^ (q ^ (2 * k))) ^ q := by rw [← pow_mul, mul_comm, pow_mul]
      have hp2 : (u ^ (q ^ 2)) ^ (q ^ (2 * k)) = (u ^ (q ^ (2 * k))) ^ (q ^ 2) := by rw [← pow_mul, mul_comm, pow_mul]
      rwa [hp1, hp2] at hpow
    have hrel_add : relTr F K 3 1 (τ * u ^ (q ^ (2 * k))) =
        relTr F K 3 1 (w ^ (q ^ (2 * k)) * u ^ (q ^ (2 * k))) := by
      rw [hw2k, add_mul, map_add]
      obtain ⟨cT, hcT⟩ := (mem_subF_one_iff _).mp hTτ_sub1
      rw [← hcT, ← Algebra.smul_def, map_smul]
      have hu2k0 : relTr F K 3 1 (u ^ (q ^ (2 * k))) = 0 := hu2k_ker
      rw [hu2k0, smul_zero, add_zero]
    rw [hrel_add, ← mul_pow]
    have hrel3_eq : ∀ z ∈ subF F K 3, relTr F K 3 1 z = z + z ^ q + z ^ (q ^ 2) := by
      intro z _
      change (∑ i ∈ Finset.range 3, z ^ (q ^ (1 * i))) = _
      simp [Finset.sum_range_succ, add_assoc]
    have hwu3 : w * u ∈ subF F K 3 := subF_mul_mem hw3 hu3
    rw [hrel3_eq _ (subF_pow_mem hwu3 _)]
    have hp1 : ((w * u) ^ (q ^ (2 * k))) ^ q = (w * u) ^ (q ^ (2 * k + 1)) := by
      rw [← pow_mul, ← pow_succ]
    have hp2 : ((w * u) ^ (q ^ (2 * k))) ^ (q ^ 2) = (w * u) ^ (q ^ (2 * k + 2)) := by
      rw [← pow_mul, ← pow_add]
    rw [hp1, hp2]
    have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hm1 | hm2
    · rw [hpow3_mod _ hwu3 (2 * k) 2 (by omega),
          hpow3_mod _ hwu3 (2 * k + 1) 0 (by omega),
          hpow3_mod _ hwu3 (2 * k + 2) 1 (by omega), pow_zero, pow_one]
      ring
    · rw [hpow3_mod _ hwu3 (2 * k) 1 (by omega),
          hpow3_mod _ hwu3 (2 * k + 1) 2 (by omega),
          hpow3_mod _ hwu3 (2 * k + 2) 0 (by omega), pow_zero, pow_one]
      ring
  -- Key orthogonality inside `F_{q^3}`: for `u, w ∈ ker T` with `u ≠ 0`, `T(w * u) = 0 ↔ w ∈ u * F`.
  have hT_wu_zero_iff : ∀ u ∈ kerT F K, u ≠ 0 → ∀ w ∈ kerT F K,
      (w * u + (w * u) ^ q + (w * u) ^ (q ^ 2) = 0) ↔ ∃ c : F, w = algebraMap F K c * u := by
    intro u hu hu0 w hw
    have hu3 : u ∈ subF F K 3 := kerT_le_subF3 hu
    have hw3 : w ∈ subF F K 3 := kerT_le_subF3 hw
    constructor
    · intro h0
      -- `1, u` are linearly independent in `subF 3` (since `T(1) = 1 ≠ 0` and `T(u) = 0`),
      -- and both lie in the 2-dim kernel of `x ↦ T(x * u)` on `subF 3`!
      let φu : subF F K 3 →ₗ[F] subF F K 1 :=
        { toFun := fun x => ⟨relTr F K 3 1 (x.1 * u),
            relTr_mem_subF_one (by decide : 0 < 3) (subF_mul_mem x.2 hu3)⟩
          map_add' := fun x y => Subtype.ext (by
            show relTr F K 3 1 ((x.1 + y.1) * u) = relTr F K 3 1 (x.1 * u) + relTr F K 3 1 (y.1 * u)
            rw [add_mul, map_add])
          map_smul' := fun c x => Subtype.ext (by
            show relTr F K 3 1 ((c • x.1) * u) = c • relTr F K 3 1 (x.1 * u)
            rw [smul_mul_assoc, map_smul]) }
      have hφu_ne : φu ≠ 0 := by
        intro hφ0
        have hu_tr : relTr F K 3 1 (u⁻¹ * u) = 0 := by
          have := congrArg (fun f : subF F K 3 →ₗ[F] subF F K 1 => (f ⟨u⁻¹, subF_inv_mem hu3⟩).1) hφ0
          exact this
        rw [inv_mul_cancel₀ hu0] at hu_tr
        have hT1 : relTr F K 3 1 (1 : K) = 1 := by
          change (∑ i ∈ Finset.range 3, (1 : K) ^ (q ^ (1 * i))) = 1
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow]
          rw [add_self_K F, zero_add]
        exact one_ne_zero (hT1.symm.trans hu_tr)
      have hdim_ker : Module.finrank F (LinearMap.ker φu) = 2 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker φu
        rw [finrank_subF_of_dvd (by decide) h3n] at hrn
        have hle1 : Module.finrank F (LinearMap.range φu) ≤ 1 := by
          have h := Submodule.finrank_le (LinearMap.range φu)
          rwa [finrank_subF_of_dvd (by decide) (one_dvd _)] at h
        have hpos : 0 < Module.finrank F (LinearMap.range φu) := by
          by_contra hle0; push Not at hle0
          have hbot := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hle0)
          apply hφu_ne; ext x
          have : φu x ∈ (⊥ : Submodule F (subF F K 1)) := hbot ▸ ⟨x, rfl⟩
          exact congrArg Subtype.val this
        omega
      let e1 : subF F K 3 := ⟨1, subF_one_mem 3⟩
      let eu : subF F K 3 := ⟨u, hu3⟩
      have he1_ker : e1 ∈ LinearMap.ker φu := by
        apply Subtype.ext; change relTr F K 3 1 (1 * u) = 0; rw [one_mul]; exact hu
      have heu_ker : eu ∈ LinearMap.ker φu := by
        apply Subtype.ext; change relTr F K 3 1 (u * u) = 0
        change (∑ i ∈ Finset.range 3, (u * u) ^ (q ^ (1 * i))) = 0
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.mul_zero, Nat.mul_one, pow_zero, pow_one]
        have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
        have hsq := congrArg (· ^ 2) huT
        rw [zero_pow (by decide : 2 ≠ 0), show (2 : ℕ) = 2 ^ 1 by norm_num,
          pow_two_add_K F 1, pow_two_add_K F 1] at hsq
        simp only [pow_one] at hsq
        have hp : ∀ t : ℕ, (u ^ 2) ^ t = (u ^ t) ^ 2 := fun t => by rw [← pow_mul, mul_comm, pow_mul]
        rw [← sq, one_mul, hp, hp]; exact hsq
      have hind : LinearIndependent F ![e1, eu] := by
        rw [linearIndependent_fin2]
        refine ⟨fun h => hu0 (congrArg Subtype.val h), fun c hc => ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hval : algebraMap F K c * u = 1 := by
          have := congrArg Subtype.val hc
          simpa [e1, eu, Algebra.smul_def] using this
        have hT1 : relTr F K 3 1 (1 : K) = 1 := by
          change (∑ i ∈ Finset.range 3, (1 : K) ^ (q ^ (1 * i))) = 1
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow]
          rw [add_self_K F, zero_add]
        have hT0 : relTr F K 3 1 (algebraMap F K c * u) = 0 := by
          rw [← Algebra.smul_def, map_smul, show relTr F K 3 1 u = 0 from hu, smul_zero]
        rw [hval, hT1] at hT0
        exact one_ne_zero hT0
      have hspan_eq : Submodule.span F ({e1, eu} : Set (subF F K 3)) = LinearMap.ker φu := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl; exact he1_ker; exact heu_ker
        · have hsp : Submodule.span F ({e1, eu} : Set (subF F K 3)) =
              Submodule.span F (Set.range ![e1, eu]) := by congr 1; ext z; simp; tauto
          rw [hsp, finrank_span_eq_card hind, Fintype.card_fin, hdim_ker]
      have hw_ker : (⟨w, hw3⟩ : subF F K 3) ∈ LinearMap.ker φu := by
        apply Subtype.ext
        change (∑ i ∈ Finset.range 3, (w * u) ^ (q ^ (1 * i))) = 0
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.mul_zero, Nat.mul_one, pow_zero, pow_one]
        exact h0
      rw [← hspan_eq, Submodule.mem_span_pair] at hw_ker
      rcases hw_ker with ⟨c₁, c₂, hc12⟩
      have hw_comb : w = algebraMap F K c₁ + algebraMap F K c₂ * u := by
        have := congrArg Subtype.val hc12
        simpa [e1, eu, Algebra.smul_def] using this.symm
      have hc1_zero : c₁ = 0 := by
        have hTw : relTr F K 3 1 w = 0 := hw
        rw [hw_comb, map_add, ← mul_one (algebraMap F K c₁), ← Algebra.smul_def, map_smul,
          ← Algebra.smul_def, map_smul, show relTr F K 3 1 u = 0 from hu, smul_zero, add_zero] at hTw
        have hT1 : relTr F K 3 1 (1 : K) = 1 := by
          change (∑ i ∈ Finset.range 3, (1 : K) ^ (q ^ (1 * i))) = 1
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, one_pow]
          rw [add_self_K F, zero_add]
        rw [hT1, Algebra.smul_def, mul_one] at hTw
        exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp hTw
      rw [hc1_zero, map_zero, zero_add] at hw_comb
      exact ⟨c₂, hw_comb⟩
    · rintro ⟨c, rfl⟩
      have hcomm : algebraMap F K c * u * u = c • (u * u) := by rw [Algebra.smul_def, mul_assoc]
      have hT : relTr F K 3 1 (c • (u * u)) = 0 := by
        rw [map_smul]
        have hu2 : relTr F K 3 1 (u * u) = 0 := by
          change (∑ i ∈ Finset.range 3, (u * u) ^ (q ^ (1 * i))) = 0
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.mul_zero, Nat.mul_one, pow_zero, pow_one]
          have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
          have hsq := congrArg (· ^ 2) huT
          rw [zero_pow (by decide : 2 ≠ 0), show (2 : ℕ) = 2 ^ 1 by norm_num,
            pow_two_add_K F 1, pow_two_add_K F 1] at hsq
          simp only [pow_one] at hsq
          have hp : ∀ t : ℕ, (u ^ 2) ^ t = (u ^ t) ^ 2 := fun t => by rw [← pow_mul, mul_comm, pow_mul]
          rw [← sq, one_mul, hp, hp]; exact hsq
        rw [hu2, smul_zero]
      rw [← hcomm] at hT
      change (∑ i ∈ Finset.range 3, (algebraMap F K c * u * u) ^ (q ^ (1 * i))) = 0 at hT
      simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.mul_zero, Nat.mul_one, pow_zero, pow_one] using hT
  -- Apply Theorem 4 (`perm_criterion_trace_form_proof`) to `A = id`, `L`.
  rw [perm_criterion_trace_form_proof k hk0 hkn (LinearMap.id : K →ₗ[F] K) L]
  have htr1 : trSum F K 1 (1 : K) = if Even n then 0 else 1 := by
    have := trSum_of_mem_subF (F := F) (K := K) (m := 1) (subF_one_mem 1)
    simpa only [Nat.div_one] using this
  -- Simplify Theorem 4 condition to `∀ u ∈ ker T \ {0}, (Even n → P⁻¹(u) ∉ u F) ∧ (Odd n → P⁻¹(u) ∈ u F)`.
  have hcrit_simp :
      (∀ x : K, x ≠ 0 → (LinearMap.id : K →ₗ[F] K) x ∈ LinearMap.range L →
        ∃ δ : K, δ ≠ 0 ∧ δ ^ (q ^ d) = δ ∧
          (∀ y : K, L y = 0 → (∑ i ∈ Finset.range n, (y * (δ * (x ^ e)⁻¹)) ^ (q ^ i)) = 0) ∧
          (∀ γ : K, L γ = (LinearMap.id : K →ₗ[F] K) x →
            (∑ i ∈ Finset.range n, (γ * (δ * (x ^ e)⁻¹)) ^ (q ^ i)) ≠
            (∑ i ∈ Finset.range n, δ ^ (q ^ i)))) ↔
      (∀ w ∈ kerT F K, w ≠ 0 →
        (Even n → ∀ c : F, P w ≠ algebraMap F K c * w) ∧
        (Odd n → ∃ c : F, P w = algebraMap F K c * w)) := by
    have hgcd3d : Nat.gcd 3 d = 1 := by
      have h3p : Nat.Prime 3 := by decide
      have h3nd : ¬ 3 ∣ d := fun h => h3k (dvd_trans h (Nat.gcd_dvd_left k n))
      exact h3p.coprime_iff_not_dvd.mpr h3nd
    constructor
    · intro hall w hw hw0
      set u := P w
      have hu_ker : u ∈ kerT F K := hP_maps_kerT w hw
      have hu0 : u ≠ 0 := fun h0 => hw0 (hP_inj_kerT w hw h0)
      have hne_val : ∀ c : F, c ≠ 0 →
          trSum F K 1 (Classical.choose (show lam * (c • u) ∈ LinearMap.range L by
            rw [himL]; exact ⟨c • u, Submodule.smul_mem _ c hu_ker, rfl⟩) *
            ((lam * (c • u)) ^ e)⁻¹) ≠ trSum F K 1 (1 : K) := by
        intro c hc0
        have hcu_mem : lam * (c • u) ∈ LinearMap.range L := by
          rw [himL]; exact ⟨c • u, Submodule.smul_mem _ c hu_ker, rfl⟩
        have hcu0 : lam * (c • u) ≠ 0 := mul_ne_zero hlam (smul_ne_zero hc0 hu0)
        obtain ⟨δ, hδ0, hδd, horth, hne⟩ := hall (lam * (c • u)) hcu0 hcu_mem
        -- Show `δ ∈ subF 1`: since `δ * ((lam * (c • u))^e)⁻¹ ∈ orth (ker L) = (lam^e)⁻¹ * ker T`!
        have hδ_orth : δ * ((lam * (c • u)) ^ e)⁻¹ ∈ (kerT F K).map (LinearMap.mulLeft F (lam ^ e)⁻¹) := by
          rw [← horth_kerL]; intro y hy; rw [trSum_one_apply]; exact horth y hy
        rcases hδ_orth with ⟨z, hz_ker, hz_eq⟩
        have hcu_inv : ((c • u) ^ e)⁻¹ ∈ kerT F K := hu_inv_e_kerT (c • u) (Submodule.smul_mem _ c hu_ker) (smul_ne_zero hc0 hu0)
        have hδ_eq : δ = z * (c • u) ^ e := by
          have h1 : (lam ^ e)⁻¹ * z = (lam ^ e)⁻¹ * (δ * ((c • u) ^ e)⁻¹) := by
            rw [mul_pow, mul_inv] at hz_eq
            calc (lam ^ e)⁻¹ * z = δ * ((lam ^ e)⁻¹ * ((c • u) ^ e)⁻¹) := hz_eq
              _ = (lam ^ e)⁻¹ * (δ * ((c • u) ^ e)⁻¹) := by ring
          have h2 : z = δ * ((c • u) ^ e)⁻¹ := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero e hlam)) h1
          rw [h2, mul_assoc, inv_mul_cancel₀ (pow_ne_zero e (smul_ne_zero hc0 hu0)), mul_one]
        have hδ3 : δ ∈ subF F K 3 := by
          rw [hδ_eq]; exact subF_mul_mem (kerT_le_subF3 hz_ker)
            (subF_pow_mem (kerT_le_subF3 (Submodule.smul_mem _ c hu_ker)) e)
        have hδ1 : δ ∈ subF F K 1 := by
          have hmem : δ ∈ subF F K 3 ⊓ subF F K d := ⟨hδ3, hδd⟩
          rwa [subF_inf_eq_gcd, hgcd3d] at hmem
        have hγ_spec := Classical.choose_spec hcu_mem
        have hneq := hne _ hγ_spec
        rw [← trSum_one_apply, ← trSum_one_apply] at hneq
        have hpull : trSum F K 1 (Classical.choose hcu_mem * (δ * ((lam * (c • u)) ^ e)⁻¹)) =
            δ * trSum F K 1 (Classical.choose hcu_mem * ((lam * (c • u)) ^ e)⁻¹) := by
          rw [← trSum_mul_left_of_mem_subF (m := 1) hδ1]; congr 1; ring
        have hpull1 : trSum F K 1 δ = δ * trSum F K 1 (1 : K) := by
          rw [← trSum_mul_left_of_mem_subF (m := 1) hδ1, mul_one]
        rw [hpull, hpull1] at hneq
        intro heq; apply hneq; rw [heq]
      -- Now evaluate for `c = 1` (even `n`) and arbitrary `c` (odd `n`).
      have hlam_u_mem : lam * u ∈ LinearMap.range L := by rw [himL]; exact ⟨u, hu_ker, rfl⟩
      have hB1 := hB_calc u hu_ker hu0 w hw rfl _ (Classical.choose_spec hlam_u_mem)
      constructor
      · intro hev c hc_eq
        have hne0 := hne_val 1 one_ne_zero
        rw [htr1, ite_eq_left_iff.mpr (fun h => (h hev).elim)] at hne0
        have h1mem : lam * ((1 : F) • u) ∈ LinearMap.range L := by simpa using hlam_u_mem
        have h1 : trSum F K 1 (Classical.choose hlam_u_mem * ((lam * u) ^ e)⁻¹) =
            trSum F K 1 (Classical.choose h1mem * ((lam * ((1 : F) • u)) ^ e)⁻¹) := by
          simp only [one_smul]
        rw [← h1, hB1] at hne0
        apply hne0
        have hc0 : c ≠ 0 := fun h0 => hu0 (by rw [hc_eq, h0, map_zero, zero_mul])
        have hw_eq : w = algebraMap F K c⁻¹ * u := by
          have hcK : algebraMap F K c ≠ 0 := fun h0 =>
            hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
          rw [map_inv₀]
          calc w = (algebraMap F K c)⁻¹ * (algebraMap F K c * w) := (inv_mul_cancel_left₀ hcK w).symm
            _ = (algebraMap F K c)⁻¹ * u := by rw [← hc_eq]
        rw [(hT_wu_zero_iff u hu_ker hu0 w hw).mpr ⟨c⁻¹, hw_eq⟩, mul_zero]
      · intro hodd
        have htr0 : trSum F K 1 (Classical.choose hlam_u_mem * ((lam * u) ^ e)⁻¹) = 0 := by
          by_contra hnz
          have hmem_F : trSum F K 1 (Classical.choose hlam_u_mem * ((lam * u) ^ e)⁻¹) ∈ subF F K 1 :=
            trSum_mem_subF (m := 1) (by decide) (one_dvd _) _
          obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp hmem_F
          have hc0 : c ≠ 0 := by intro h0; subst h0; simp at hc; exact hnz hc.symm
          have hcu_mem : lam * (c • u) ∈ LinearMap.range L := by
            rw [himL]; exact ⟨c • u, Submodule.smul_mem _ c hu_ker, rfl⟩
          have hL_eq : L (Classical.choose hcu_mem) = L (c • Classical.choose hlam_u_mem) := by
            rw [Classical.choose_spec hcu_mem, map_smul, Classical.choose_spec hlam_u_mem, mul_smul_comm]
          have htr_c : trSum F K 1 (Classical.choose hcu_mem * ((lam * (c • u)) ^ e)⁻¹) = 1 := by
            have hv_orth : ((lam * (c • u)) ^ e)⁻¹ ∈ orth F K (LinearMap.ker L) := by
              rw [horth_kerL, mul_pow, mul_inv]
              exact ⟨((c • u) ^ e)⁻¹, hu_inv_e_kerT _ (Submodule.smul_mem _ c hu_ker) (smul_ne_zero hc0 hu0), rfl⟩
            rw [trSum_gamma_indep hv_orth hL_eq]
            have hce : (lam * (c • u)) ^ e = algebraMap F K (c ^ 2) * (lam * u) ^ e := by
              rw [mul_smul_comm, Algebra.smul_def, mul_pow]
              have : (algebraMap F K c) ^ e = algebraMap F K (c ^ 2) := by
                dsimp only [e]; rw [pow_succ, pow_q_algebraMap (F := F) (K := K), map_pow, sq]
              rw [this]
            have hmul : (c • Classical.choose hlam_u_mem) * ((lam * (c • u)) ^ e)⁻¹ =
                algebraMap F K c⁻¹ * (Classical.choose hlam_u_mem * ((lam * u) ^ e)⁻¹) := by
              rw [hce, mul_inv, Algebra.smul_def, map_pow, sq, mul_inv, map_inv₀]
              have hcK : algebraMap F K c ≠ 0 := fun h0 =>
                hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
              calc algebraMap F K c * Classical.choose hlam_u_mem *
                    ((algebraMap F K c)⁻¹ * (algebraMap F K c)⁻¹ * ((lam * u) ^ e)⁻¹)
                  = (algebraMap F K c * (algebraMap F K c)⁻¹) * (algebraMap F K c)⁻¹ *
                      (Classical.choose hlam_u_mem * ((lam * u) ^ e)⁻¹) := by ring
                _ = (algebraMap F K c)⁻¹ * (Classical.choose hlam_u_mem * ((lam * u) ^ e)⁻¹) := by
                      rw [mul_inv_cancel₀ hcK, one_mul]
            rw [hmul, trSum_mul_left_of_mem_subF (m := 1) ((mem_subF_one_iff _).mpr ⟨c⁻¹, rfl⟩),
              ← hc, ← map_mul, inv_mul_cancel₀ hc0, map_one]
          have hne_c := hne_val c hc0
          rw [htr_c, htr1, ite_eq_right_iff.mpr (fun hev => ((Nat.not_even_iff_odd.mpr hodd) hev).elim)] at hne_c
          exact hne_c rfl
        rw [hB1] at htr0
        have hT0 := (mul_eq_zero.mp htr0).resolve_left (inv_ne_zero (pow_ne_zero _ hu0))
        obtain ⟨c, hc⟩ := (hT_wu_zero_iff u hu_ker hu0 w hw).mp hT0
        have hc0 : c ≠ 0 := fun h0 => hw0 (by rw [hc, h0, map_zero, zero_mul])
        refine ⟨c⁻¹, ?_⟩
        have hcK : algebraMap F K c ≠ 0 := fun h0 =>
          hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
        rw [hc, map_inv₀, inv_mul_cancel_left₀ hcK]
    · intro hall x hx0 hxL
      rw [LinearMap.id_apply, himL] at hxL
      rcases hxL with ⟨u, hu_ker, hx_eq⟩
      simp only [LinearMap.mulLeft_apply] at hx_eq
      subst hx_eq
      have hu0 : u ≠ 0 := fun h0 => hx0 (by rw [h0, mul_zero])
      obtain ⟨w, ⟨hw_ker, hPw⟩, _⟩ := hP_bij_kerT u hu_ker
      have hw0 : w ≠ 0 := fun h0 => hu0 (by rw [← hPw, h0, map_zero])
      refine ⟨1, one_ne_zero, one_pow _, ?_, ?_⟩
      · intro y hy
        rw [one_mul, ← trSum_one_apply]
        have hv : ((lam * u) ^ e)⁻¹ ∈ orth F K (LinearMap.ker L) := by
          rw [horth_kerL, mul_pow, mul_inv]
          exact ⟨(u ^ e)⁻¹, hu_inv_e_kerT u hu_ker hu0, rfl⟩
        exact hv y hy
      · intro γ hγ
        rw [one_mul, ← trSum_one_apply, ← trSum_one_apply, hB_calc u hu_ker hu0 w hw_ker hPw γ hγ, htr1]
        rcases Nat.even_or_odd n with hev | hodd
        · rw [ite_eq_left_iff.mpr (fun h => (h hev).elim)]
          apply mul_ne_zero (inv_ne_zero (pow_ne_zero _ hu0))
          intro hT0
          obtain ⟨c, hc⟩ := (hT_wu_zero_iff u hu_ker hu0 w hw_ker).mp hT0
          have hc0 : c ≠ 0 := fun h0 => hw0 (by rw [hc, h0, map_zero, zero_mul])
          have hcK : algebraMap F K c ≠ 0 := fun h0 =>
            hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
          apply (hall w hw_ker hw0).1 hev c⁻¹
          rw [hPw, hc, map_inv₀, inv_mul_cancel_left₀ hcK]
        · rw [ite_eq_right_iff.mpr (fun h => ((Nat.not_even_iff_odd.mpr hodd) h).elim)]
          obtain ⟨c, hc⟩ := (hall w hw_ker hw0).2 hodd
          have hc0 : c ≠ 0 := fun h0 => hu0 (by rw [← hPw, hc, h0, map_zero, zero_mul])
          have hcK : algebraMap F K c ≠ 0 := fun h0 =>
            hc0 ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
          have hw_eq : w = algebraMap F K c⁻¹ * u := by
            rw [← hPw, hc, map_inv₀, inv_mul_cancel_left₀ hcK]
          rw [(hT_wu_zero_iff u hu_ker hu0 w hw_ker).mpr ⟨c⁻¹, hw_eq⟩, mul_zero]
          exact zero_ne_one
  rw [hcrit_simp]
  -- Finally connect eigenvalue conditions on `P` on `ker T` with the explicit polynomial criteria!
  have hP_scalar_iff : (∀ w ∈ kerT F K, w ≠ 0 → ∃ c : F, P w = algebraMap F K c * w) ↔ β = 0 := by
    constructor
    · intro hall
      by_contra hβ0
      -- Since `dim(ker T) = 2`, pick two linearly independent `w₁, w₂ ∈ ker T`.
      have hdim2 : Module.finrank F (kerT F K) = 2 := finrank_kerT h3n
      have hne0 : kerT F K ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim2; omega
      obtain ⟨w₁, hw₁, hw₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
      have hspan1_lt : Submodule.span F {w₁} < kerT F K := by
        refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw₁)) ?_
        intro heq; rw [← heq, finrank_span_singleton hw₁0] at hdim2; omega
      obtain ⟨w₂, hw₂, hw₂_nspan⟩ := IsConcreteLE.exists_of_lt hspan1_lt
      have hw₂0 : w₂ ≠ 0 := fun h => hw₂_nspan (by rw [h]; exact Submodule.zero_mem _)
      have hw₁₂0 : w₁ + w₂ ≠ 0 := fun h => hw₂_nspan (by
        have heq : w₂ = w₁ := ((add_eq_zero_iff_eq_K F w₁ w₂).mp h).symm
        rw [heq]; exact Submodule.subset_span rfl)
      obtain ⟨c₁, hc₁⟩ := hall w₁ hw₁ hw₁0
      obtain ⟨c₂, hc₂⟩ := hall w₂ hw₂ hw₂0
      obtain ⟨c₁₂, hc₁₂⟩ := hall (w₁ + w₂) (Submodule.add_mem _ hw₁ hw₂) hw₁₂0
      have hlin : algebraMap F K (c₁₂ + c₁) * w₁ = algebraMap F K (c₁₂ + c₂) * w₂ := by
        have hadd := map_add P w₁ w₂
        rw [hc₁, hc₂, hc₁₂] at hadd
        have h0 : (algebraMap F K c₁₂ + algebraMap F K c₁) * w₁ +
            (algebraMap F K c₁₂ + algebraMap F K c₂) * w₂ = 0 := by
          calc (algebraMap F K c₁₂ + algebraMap F K c₁) * w₁ +
                (algebraMap F K c₁₂ + algebraMap F K c₂) * w₂
              = algebraMap F K c₁₂ * (w₁ + w₂) + (algebraMap F K c₁ * w₁ + algebraMap F K c₂ * w₂) := by ring
            _ = 0 := by rw [hadd, add_self_K F]
        rw [map_add, map_add]
        exact (add_eq_zero_iff_eq_K F _ _).mp h0
      have hc12_eq : c₁₂ = c₂ := by
        by_contra hne
        have hnz : c₁₂ + c₂ ≠ 0 := by
          intro h0; exact hne (CharTwo.add_eq_zero.mp h0)
        apply hw₂_nspan
        rw [Submodule.mem_span_singleton]
        refine ⟨(c₁₂ + c₂)⁻¹ * (c₁₂ + c₁), ?_⟩
        rw [Algebra.smul_def, map_mul, map_inv₀, mul_assoc, hlin]
        have hnzK : algebraMap F K (c₁₂ + c₂) ≠ 0 := fun h0 =>
          hnz ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0)
        rw [inv_mul_cancel_left₀ hnzK]
      have hc1_eq : c₁ = c₂ := by
        rw [hc12_eq, show c₂ + c₂ = 0 from CharTwo.add_self_eq_zero c₂, map_zero, zero_mul] at hlin
        have h0 := (mul_eq_zero.mp hlin).resolve_right hw₁0
        have h0' := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp h0
        exact (CharTwo.add_eq_zero.mp h0').symm
      -- So `P w = c₂ * w` for all `w ∈ ker T` (since `w₁, w₂` span `ker T`), forcing degree-`q` poly `(α+c₂)X + β X^q` to have `q^2` roots!
      have hspan12 : Submodule.span F ({w₁, w₂} : Set K) = kerT F K := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl; exact hw₁; exact hw₂
        · have hind : LinearIndependent F ![w₁, w₂] := by
            rw [linearIndependent_fin2]
            refine ⟨hw₂0, fun c hc => ?_⟩
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
            have hc0 : c ≠ 0 := fun h0 => hw₁0 (by rw [← hc, h0, zero_smul])
            apply hw₂_nspan; rw [Submodule.mem_span_singleton]
            refine ⟨c⁻¹, ?_⟩; rw [← hc, inv_smul_smul₀ hc0]
          have hsp : Submodule.span F ({w₁, w₂} : Set K) = Submodule.span F (Set.range ![w₁, w₂]) := by
            congr 1; ext z; simp; tauto
          rw [hsp, finrank_span_eq_card hind, Fintype.card_fin, hdim2]
      have hall_c2 : ∀ w ∈ kerT F K, (α + algebraMap F K c₂) * w + β * w ^ q = 0 := by
        intro w hw
        rw [← hspan12, Submodule.mem_span_pair] at hw
        rcases hw with ⟨t₁, t₂, rfl⟩
        have hPw : P (t₁ • w₁ + t₂ • w₂) = algebraMap F K c₂ * (t₁ • w₁ + t₂ • w₂) := by
          rw [map_add, map_smul, map_smul, hc₁, hc₂, hc1_eq, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]; ring
        have : P (t₁ • w₁ + t₂ • w₂) + algebraMap F K c₂ * (t₁ • w₁ + t₂ • w₂) = 0 := by
          rw [hPw, add_self_K F]
        change α * _ + β * _ ^ q + _ = 0 at this
        simpa [add_mul, add_assoc, add_comm, add_left_comm] using this
      let Q : Polynomial K := Polynomial.C (α + algebraMap F K c₂) * Polynomial.X + Polynomial.C β * Polynomial.X ^ q
      have hQ_ne : Q ≠ 0 := by
        intro h0
        have hcoeff := congrArg (fun p : Polynomial K => p.coeff q) h0
        have h1lt : 1 < q := one_lt_card_F (F := F)
        have hq1 : q ≠ 1 := by omega
        simp only [Q, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero, hq1, ↓reduceIte, zero_add] at hcoeff
        exact hβ0 hcoeff
      have hQ_deg : Q.natDegree ≤ q := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp; exact le_of_lt (one_lt_card_F (F := F)))
        · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
      have hker_card : (Finset.univ.filter fun w : K => w ∈ kerT F K).card = q ^ 2 := by
        have h1 : Nat.card (kerT F K) = q ^ 2 := by
          rw [← hdim2]; simpa only [Nat.card_eq_fintype_card] using Module.card_eq_pow_finrank (K := F) (V := kerT F K)
        rw [Nat.card_eq_fintype_card,
          Fintype.card_of_subtype (Finset.univ.filter fun w : K => w ∈ kerT F K) (fun x => by simp)] at h1
        exact h1
      have hsub : (Finset.univ.filter fun w : K => w ∈ kerT F K) ⊆ Q.roots.toFinset := by
        intro w hw
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot.def]
        simpa [Q] using hall_c2 w (Finset.mem_filter.mp hw).2
      have hq2_le : q ^ 2 ≤ q := by
        calc q ^ 2 = (Finset.univ.filter fun w : K => w ∈ kerT F K).card := hker_card.symm
          _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Q.roots.card := Multiset.toFinset_card_le _
          _ ≤ Q.natDegree := Polynomial.card_roots' _
          _ ≤ q := hQ_deg
      have h1lt : 1 < q := one_lt_card_F (F := F)
      nlinarith
    · intro hβ0 w _ _
      have hα1 : α ∈ subF F K 1 := by
        have : α ^ q ∈ subF F K 1 := by simpa [s, hβ0] using hs_sub
        rw [mem_subF, pow_one] at this ⊢
        exact pow_q_injective (F := F) 1 (by simpa only [pow_one] using this)
      obtain ⟨c, hc⟩ := (mem_subF_one_iff α).mp hα1
      refine ⟨c, ?_⟩
      change α * w + β * w ^ q = algebraMap F K c * w
      rw [hβ0, zero_mul, add_zero, hc]
  have hP_no_eig_iff :
      (∀ w ∈ kerT F K, w ≠ 0 → ∀ c : F, P w ≠ algebraMap F K c * w) ↔
      (Tβ ≠ 0 ∧ (∑ j ∈ Finset.range (Nat.log 2 q),
        ((β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) * Tβ⁻¹ ^ 2) ^ (2 ^ j)) = 1) := by
    have hno_root_iff :
        (∀ w ∈ kerT F K, w ≠ 0 → ∀ c : F, P w ≠ algebraMap F K c * w) ↔
        ∀ x : K, x ∈ subF F K 1 → x ^ 2 + Tβ * x + C ≠ 0 := by
      constructor
      · intro hno x hx1 hroot
        have hβ0 : β ≠ 0 := by
          intro hb
          have hdim2 : Module.finrank F (kerT F K) = 2 := finrank_kerT h3n
          have hne0 : kerT F K ≠ ⊥ := by intro h; rw [h, finrank_bot] at hdim2; omega
          obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne0
          obtain ⟨c, hc⟩ := hP_scalar_iff.mpr hb w hw hw0
          exact hno w hw hw0 c hc
        -- Factor `(P + x I)(P + (x + Tβ) I) = 0` on `ker T`.
        obtain ⟨c₂, hc₂⟩ := (mem_subF_one_iff _).mp (Submodule.add_mem _ hx1 hTβ_sub1)
        obtain ⟨c₁, hc₁⟩ := (mem_subF_one_iff x).mp hx1
        have hex_v : ∃ v ∈ kerT F K, P v + algebraMap F K c₂ * v ≠ 0 := by
          by_contra hall0; push Not at hall0
          have hβz : β = 0 := hP_scalar_iff.mp fun w hw _ => ⟨c₂, (add_eq_zero_iff_eq_K F _ _).mp (hall0 w hw)⟩
          exact hβ0 hβz
        obtain ⟨v, hv, hv_ne⟩ := hex_v
        set u := P v + algebraMap F K c₂ * v
        have hu_ker : u ∈ kerT F K := Submodule.add_mem _ (hP_maps_kerT v hv)
          (by rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c₂ hv)
        apply hno u hu_ker hv_ne c₁
        have hPu : P u = P (P v) + algebraMap F K c₂ * P v := by
          simp only [u, map_add, ← Algebra.smul_def, map_smul]
        rw [hPu, hP_CH v hv, hc₁, hc₂]
        have hcancel : (Tβ * P v + C * v) + (x + Tβ) * P v = x * (P v + (x + Tβ) * v) := by
          calc (Tβ * P v + C * v) + (x + Tβ) * P v
              = x * P v + (Tβ * P v + Tβ * P v) + C * v := by ring
            _ = x * P v + C * v := by rw [add_self_K F, add_zero]
            _ = x * P v + C * v + ((x ^ 2 + Tβ * x) * v + (x ^ 2 + Tβ * x) * v) := by
                  rw [add_self_K F, add_zero]
            _ = x * (P v + (x + Tβ) * v) + (x ^ 2 + Tβ * x + C) * v := by ring
            _ = x * (P v + (x + Tβ) * v) := by rw [hroot, zero_mul, add_zero]
        simpa only [u, hc₂] using hcancel
      · intro hno_root w hw hw0 c hPw
        have hc1 : algebraMap F K c ∈ subF F K 1 := (mem_subF_one_iff _).mpr ⟨c, rfl⟩
        apply hno_root (algebraMap F K c) hc1
        have hch := hP_CH w hw
        have hPP : P (P w) = (algebraMap F K c) ^ 2 * w := by
          rw [hPw, ← Algebra.smul_def, map_smul, hPw, Algebra.smul_def, sq, mul_assoc]
        rw [hPP, hPw] at hch
        have h0 : ((algebraMap F K c) ^ 2 + Tβ * algebraMap F K c + C) * w = 0 := by
          calc ((algebraMap F K c) ^ 2 + Tβ * algebraMap F K c + C) * w
              = (algebraMap F K c) ^ 2 * w + (Tβ * (algebraMap F K c * w) + C * w) := by ring
            _ = 0 := by rw [hch, add_self_K F]
        exact (mul_eq_zero.mp h0).resolve_right hw0
    rw [hno_root_iff]
    constructor
    · intro hno
      have hTβ0 : Tβ ≠ 0 := by
        intro h0
        -- If `Tβ = 0`, `x^2 = C` has a root in `subF 1` since `x ↦ x^2` permutes `F`!
        obtain ⟨cC, hcC⟩ := (mem_subF_one_iff C).mp hC_sub1
        obtain ⟨cx, hcx⟩ := (pow_two_bijective F (K := F)).2 cC
        dsimp only at hcx
        apply hno (algebraMap F K cx) ((mem_subF_one_iff _).mpr ⟨cx, rfl⟩)
        rw [h0, zero_mul, add_zero, ← map_pow, hcx, hcC, add_self_K F]
      refine ⟨hTβ0, ?_⟩
      -- Substituting `x = Tβ * y`, `y^2 + y + C * Tβ⁻¹^2 ≠ 0` for all `y ∈ subF 1`.
      have hγ_sub1 : C * Tβ⁻¹ ^ 2 ∈ subF F K 1 := subF_mul_mem hC_sub1 (subF_pow_mem (subF_inv_mem hTβ_sub1) 2)
      have hno_y : ¬ ∃ y : K, y ∈ subF F K 1 ∧ y ^ 2 + y = C * Tβ⁻¹ ^ 2 := by
        rintro ⟨y, hy1, hy_eq⟩
        apply hno (Tβ * y) (subF_mul_mem hTβ_sub1 hy1)
        have h1 : (Tβ * y) ^ 2 + Tβ * (Tβ * y) + C = Tβ ^ 2 * (y ^ 2 + y + C * Tβ⁻¹ ^ 2) := by
          have : Tβ ^ 2 * (C * Tβ⁻¹ ^ 2) = C := by
            rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hTβ0, one_pow, mul_one]
          calc (Tβ * y) ^ 2 + Tβ * (Tβ * y) + C = Tβ ^ 2 * (y ^ 2 + y) + Tβ ^ 2 * (C * Tβ⁻¹ ^ 2) := by
                rw [this]; ring
            _ = Tβ ^ 2 * (y ^ 2 + y + C * Tβ⁻¹ ^ 2) := by ring
        rw [h1, hy_eq, add_self_K F, mul_zero]
      have htr_ne0 : (∑ j ∈ Finset.range (Nat.log 2 q), (C * Tβ⁻¹ ^ 2) ^ (2 ^ j)) ≠ 0 := by
        intro h0; exact hno_y ((exists_quad_root_iff_absTr_eq_zero hγ_sub1).mpr h0)
      have htr_eq1 : (∑ j ∈ Finset.range (Nat.log 2 q), (C * Tβ⁻¹ ^ 2) ^ (2 ^ j)) = 1 :=
        (absTr_mem_zero_one hγ_sub1).resolve_left htr_ne0
      -- Show `absTr(C * Tβ⁻¹^2) = absTr(T(β^(q+1)) * Tβ⁻¹^2)` since `(s * Tβ⁻¹)^2 + (s * Tβ⁻¹)` has absTr `0`!
      have hsplit : C * Tβ⁻¹ ^ 2 = ((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) +
          (β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) * Tβ⁻¹ ^ 2 := by
        rw [hC_formula, add_mul, add_mul]
        have h1 : s * Tβ * Tβ⁻¹ ^ 2 = s * Tβ⁻¹ := by
          rw [sq, mul_assoc s Tβ, ← mul_assoc Tβ, mul_inv_cancel₀ hTβ0, one_mul]
        rw [h1, mul_pow]
      have htr_quad0 : (∑ j ∈ Finset.range (Nat.log 2 q), ((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) ^ (2 ^ j)) = 0 :=
        (exists_quad_root_iff_absTr_eq_zero (Submodule.add_mem _
          (subF_pow_mem (subF_mul_mem hs_sub (subF_inv_mem hTβ_sub1)) 2)
          (subF_mul_mem hs_sub (subF_inv_mem hTβ_sub1)))).mp
          ⟨s * Tβ⁻¹, subF_mul_mem hs_sub (subF_inv_mem hTβ_sub1), rfl⟩
      rw [hsplit] at htr_eq1
      have hsum_add : (∑ j ∈ Finset.range (Nat.log 2 q),
          (((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) +
            (β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) * Tβ⁻¹ ^ 2) ^ (2 ^ j)) =
          (∑ j ∈ Finset.range (Nat.log 2 q), ((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) ^ (2 ^ j)) +
          (∑ j ∈ Finset.range (Nat.log 2 q),
            ((β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) * Tβ⁻¹ ^ 2) ^ (2 ^ j)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        exact pow_two_add_K F j _ _
      rw [hsum_add, htr_quad0, zero_add] at htr_eq1
      exact htr_eq1
    · rintro ⟨hTβ0, htr1_eq⟩ x hx1 hroot
      have hsplit : C * Tβ⁻¹ ^ 2 = ((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) +
          (β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) * Tβ⁻¹ ^ 2 := by
        rw [hC_formula, add_mul, add_mul]
        have h1 : s * Tβ * Tβ⁻¹ ^ 2 = s * Tβ⁻¹ := by
          rw [sq, mul_assoc s Tβ, ← mul_assoc Tβ, mul_inv_cancel₀ hTβ0, one_mul]
        rw [h1, mul_pow]
      have hy_eq : (x * Tβ⁻¹) ^ 2 + x * Tβ⁻¹ = C * Tβ⁻¹ ^ 2 := by
        have h1 : (x * Tβ⁻¹) ^ 2 + x * Tβ⁻¹ + C * Tβ⁻¹ ^ 2 = (x ^ 2 + Tβ * x + C) * Tβ⁻¹ ^ 2 := by
          have h2 : Tβ * x * Tβ⁻¹ ^ 2 = x * Tβ⁻¹ := by
            rw [sq, mul_comm Tβ x, mul_assoc x Tβ, ← mul_assoc Tβ, mul_inv_cancel₀ hTβ0, one_mul]
          symm; rw [add_mul, add_mul, h2, ← mul_pow]
        rw [hroot, zero_mul] at h1
        exact (add_eq_zero_iff_eq_K F _ _).mp h1
      have hγ_sub1 : C * Tβ⁻¹ ^ 2 ∈ subF F K 1 := subF_mul_mem hC_sub1 (subF_pow_mem (subF_inv_mem hTβ_sub1) 2)
      have htr0 := (exists_quad_root_iff_absTr_eq_zero hγ_sub1).mp
        ⟨x * Tβ⁻¹, subF_mul_mem hx1 (subF_inv_mem hTβ_sub1), hy_eq⟩
      have htr_quad0 : (∑ j ∈ Finset.range (Nat.log 2 q), ((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) ^ (2 ^ j)) = 0 :=
        (exists_quad_root_iff_absTr_eq_zero (Submodule.add_mem _
          (subF_pow_mem (subF_mul_mem hs_sub (subF_inv_mem hTβ_sub1)) 2)
          (subF_mul_mem hs_sub (subF_inv_mem hTβ_sub1)))).mp
          ⟨s * Tβ⁻¹, subF_mul_mem hs_sub (subF_inv_mem hTβ_sub1), rfl⟩
      rw [hsplit] at htr0
      have hsum_add : (∑ j ∈ Finset.range (Nat.log 2 q),
          (((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) +
            (β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) * Tβ⁻¹ ^ 2) ^ (2 ^ j)) =
          (∑ j ∈ Finset.range (Nat.log 2 q), ((s * Tβ⁻¹) ^ 2 + s * Tβ⁻¹) ^ (2 ^ j)) +
          (∑ j ∈ Finset.range (Nat.log 2 q),
            ((β ^ (q + 1) + (β ^ (q + 1)) ^ q + (β ^ (q + 1)) ^ (q ^ 2)) * Tβ⁻¹ ^ 2) ^ (2 ^ j)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        exact pow_two_add_K F j _ _
      rw [hsum_add, htr_quad0, zero_add, htr1_eq] at htr0
      exact one_ne_zero htr0
  rcases Nat.even_or_odd n with hev | hodd
  · have hnot_odd : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
    simp only [hev, hnot_odd, true_imp_iff, false_imp_iff, and_true, true_and, false_and, or_false]
    exact hP_no_eig_iff
  · have hnot_ev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hodd, hnot_ev, true_imp_iff, false_imp_iff, true_and, false_and, false_or]
    exact hP_scalar_iff

/-! ### Lemmas `kernel` and `trace_intersection` -/

omit [Fintype F] [CharP F 2] [Fintype K] in
/-- Lemma `kernel` in arXiv:2612.46533: `ker φ ≤ ker ψ ↔ ∃ ell, ψ = ell ∘ φ`. -/
lemma kernel_factor_lemma (φ ψ : K →ₗ[F] K) :
    LinearMap.ker φ ≤ LinearMap.ker ψ ↔ ∃ ell : K →ₗ[F] K, ψ = ell.comp φ := by
  constructor
  · intro hle
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker φ)
    obtain ⟨R', hR'⟩ := Submodule.exists_isCompl (LinearMap.range φ)
    let φC : C →ₗ[F] LinearMap.range φ :=
      { toFun := fun c => ⟨φ c.1, ⟨c.1, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add φ a.1 b.1)
        map_smul' := fun r a => Subtype.ext (map_smul φ r a.1) }
    have hφC_inj : Function.Injective φC := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hker : c.1 ∈ LinearMap.ker φ := congrArg Subtype.val hc
      exact Subtype.ext (Submodule.disjoint_def.mp hC.1 c.1 hker c.2)
    have hφC_surj : Function.Surjective φC := by
      rintro ⟨_, ⟨x, rfl⟩⟩
      have hx : x ∈ LinearMap.ker φ ⊔ C := by rw [codisjoint_iff.mp hC.2]; trivial
      rcases Submodule.mem_sup.mp hx with ⟨z, hz, c, hc, rfl⟩
      refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
      change φ c = φ (z + c)
      rw [map_add, LinearMap.mem_ker.mp hz, zero_add]
    let eφ : C ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofBijective φC ⟨hφC_inj, hφC_surj⟩
    let ell : K →ₗ[F] K :=
      (ψ.comp C.subtype).comp (eφ.symm.toLinearMap.comp (Submodule.projectionOnto (LinearMap.range φ) R' hR'))
    refine ⟨ell, ?_⟩
    ext x
    have hx : x ∈ LinearMap.ker φ ⊔ C := by rw [codisjoint_iff.mp hC.2]; trivial
    rcases Submodule.mem_sup.mp hx with ⟨z, hz, c, hc, rfl⟩
    have hφ_eq : φ (z + c) = φ c := by rw [map_add, LinearMap.mem_ker.mp hz, zero_add]
    have hψ_eq : ψ (z + c) = ψ c := by rw [map_add, LinearMap.mem_ker.mp (hle hz), zero_add]
    rw [hψ_eq, LinearMap.comp_apply, hφ_eq]
    change ψ c = ψ (eφ.symm (Submodule.projectionOnto (LinearMap.range φ) R' hR' (⟨φ c, ⟨c, rfl⟩⟩ : LinearMap.range φ))).1
    rw [Submodule.projectionOnto_apply_left hR' ⟨φ c, ⟨c, rfl⟩⟩]
    have hinv : eφ.symm ⟨φ c, ⟨c, rfl⟩⟩ = ⟨c, hc⟩ := eφ.symm_apply_apply ⟨c, hc⟩
    rw [hinv]
  · rintro ⟨ell, rfl⟩ x hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

/-- Nondegeneracy of `relTr F K m 1` on `subF F K m` when `m ∣ n`. -/
lemma relTr_nondegenerate_subF {m : ℕ} (hm0 : 0 < m) (hmn : m ∣ Module.finrank F K)
    {a : K} (ha : a ∈ subF F K m) (h0 : ∀ b ∈ subF F K m, relTr F K m 1 (a * b) = 0) :
    a = 0 := by
  apply trSum_nondegenerate (F := F)
  intro x
  rw [← relTr_trSum (m := 1) (r := m) (by decide) (one_dvd m) hmn,
    trSum_mul_left_of_mem_subF ha]
  exact h0 (trSum F K m x) (trSum_mem_subF hm0 hmn x)

/-- Tower identity for `relTr`: `relTr m 1 (relTr d m x) = relTr d 1 x` for `m ∣ d`. -/
lemma relTr_comp_one {m d : ℕ} (hm0 : 0 < m) (hmd : m ∣ d) (x : K) :
    relTr F K m 1 (relTr F K d m x) = relTr F K d 1 x := by
  set a := d / m
  have ha : m * a = d := Nat.mul_div_cancel' hmd
  simp only [relTr, LinearMap.coe_mk, AddHom.coe_mk, Nat.div_one, one_mul]
  have h1 : ∀ j ∈ Finset.range m,
      (∑ i ∈ Finset.range a, x ^ (Fintype.card F ^ (m * i))) ^ (Fintype.card F ^ j) =
      ∑ i ∈ Finset.range a, x ^ (Fintype.card F ^ (m * i + j)) := by
    intro j _
    rw [pow_q_sum (F := F)]
    apply Finset.sum_congr rfl; intro i _
    rw [← pow_mul, ← pow_add]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun t _ => (t / m, t % m)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_range] at ht
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [ha])),
      Finset.mem_range.mpr (Nat.mod_lt t hm0)⟩
  · intro t₁ _ t₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    rw [← Nat.div_add_mod t₁ m, ← Nat.div_add_mod t₂ m, h1, h2]
  · intro ⟨i, j⟩ hij
    rcases Finset.mem_product.mp hij with ⟨hi, hj⟩
    rw [Finset.mem_range] at hi hj
    refine ⟨m * i + j, Finset.mem_range.mpr ?_, ?_⟩
    · have : m * i + j < m * (i + 1) := by rw [Nat.mul_succ]; omega
      exact lt_of_lt_of_le this (by rw [← ha]; exact Nat.mul_le_mul_left m (Nat.succ_le_of_lt hi))
    · exact Prod.ext
        (by rw [Nat.mul_add_div hm0, Nat.div_eq_of_lt hj, add_zero])
        (by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj])
  · intro t _
    congr 2; rw [Nat.div_add_mod]

/-- For `d ∣ n`, `r ∣ n`, `m = gcd(d, r)`, `L0 = lcm(d, r)`, the trace `relTr L0 r` restricts
on `subF d` to `relTr d m`. -/
lemma relTr_lcm_eq_relTr_gcd {d r : ℕ} (hd0 : 0 < d) (hr0 : 0 < r)
    {x : K} (hx : x ∈ subF F K d) :
    relTr F K (Nat.lcm d r) r x = relTr F K d (Nat.gcd d r) x := by
  set m := Nat.gcd d r
  have hm0 : 0 < m := Nat.gcd_pos_of_pos_left r hd0
  set a := d / m
  set b := r / m
  have ha : m * a = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d r)
  have hb : m * b = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right d r)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hm0
  have hlcm_div : Nat.lcm d r / r = a := by
    have hmul : m * Nat.lcm d r = d * r := Nat.gcd_mul_lcm d r
    have h1 : Nat.lcm d r = r * a := by
      have : m * Nat.lcm d r = m * (r * a) := by rw [hmul, ← ha]; ring
      exact Nat.eq_of_mul_eq_mul_left hm0 this
    rw [h1, Nat.mul_div_cancel_left _ hr0]
  have ha0 : 0 < a := Nat.div_pos (Nat.le_of_dvd hd0 (Nat.gcd_dvd_left d r)) hm0
  have hpow_d : ∀ t : ℕ, x ^ (Fintype.card F ^ t) = x ^ (Fintype.card F ^ (t % d)) := by
    intro t
    have hdiv : t = d * (t / d) + t % d := (Nat.div_add_mod t d).symm
    conv_lhs => rw [hdiv, pow_add, pow_mul, pow_q_mul_of_mem_subF hx]
  simp only [relTr, LinearMap.coe_mk, AddHom.coe_mk, hlcm_div]
  refine Finset.sum_bij (fun i _ => (b * i) % a) ?_ ?_ ?_ ?_
  · intro i _; exact Finset.mem_range.mpr (Nat.mod_lt _ ha0)
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    have hmod : ((b * i₁ : ℕ) : ZMod a) = ((b * i₂ : ℕ) : ZMod a) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr heq
    push_cast at hmod
    have hbu : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    have hi_zmod : (i₁ : ZMod a) = (i₂ : ZMod a) := hbu.mul_left_cancel hmod
    have hi_mod := (ZMod.natCast_eq_natCast_iff' i₁ i₂ a).mp hi_zmod
    rwa [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hi_mod
  · intro j hj
    rw [Finset.mem_range] at hj
    have hbu : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    obtain ⟨u, hu⟩ := hbu
    set inv_b : ZMod a := ↑(u⁻¹)
    set i := (inv_b * (j : ZMod a)).val
    have : NeZero a := ⟨Nat.ne_of_gt ha0⟩
    refine ⟨i, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    have hcast : ((b * i : ℕ) : ZMod a) = (j : ZMod a) := by
      push_cast
      rw [show (i : ZMod a) = inv_b * (j : ZMod a) from ZMod.natCast_zmod_val _]
      rw [← mul_assoc, ← hu, show (u : ZMod a) * inv_b = 1 by simp [inv_b], one_mul]
    have hmod := (ZMod.natCast_eq_natCast_iff' (b * i) j a).mp hcast
    rwa [Nat.mod_eq_of_lt hj] at hmod
  · intro i _
    rw [hpow_d (r * i)]
    congr 2
    rw [← hb, ← ha, mul_assoc, Nat.mul_mod_mul_left]

lemma relTr_mul_left_of_mem_subF {r m : ℕ} {c : K} (hc : c ∈ subF F K m) (x : K) :
    relTr F K r m (c * x) = c * relTr F K r m x := by
  simp only [relTr, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [mul_pow, pow_q_mul_of_mem_subF hc i]

/-- Lemma `trace_intersection` in arXiv:2612.46533. -/
lemma trace_intersection_lemma {d r : ℕ} (hd0 : 0 < d) (hr0 : 0 < r)
    (hdn : d ∣ Module.finrank F K) (hrn : r ∣ Module.finrank F K)
    (U V : Submodule F K)
    (hUE : U ≤ subF F K r)
    (hUM : ∀ a ∈ subF F K (Nat.gcd d r), ∀ u ∈ U, a * u ∈ U)
    (hU_big : Nat.gcd d r < Module.finrank F U)
    (hdim : Module.finrank F U = Module.finrank F V) :
    (∀ u ∈ U, u ≠ 0 → ∃ δ ∈ subF F K d, δ * u ∈ V ∧ relTr F K d 1 δ ≠ 0) ↔
    ∃ lam ∈ subF F K d, relTr F K d (Nat.gcd d r) lam = 1 ∧
      V = U.map (LinearMap.mulLeft F lam) := by
  classical
  set m := Nat.gcd d r
  have hm0 : 0 < m := Nat.gcd_pos_of_pos_left r hd0
  have hmd : m ∣ d := Nat.gcd_dvd_left d r
  have hmr : m ∣ r := Nat.gcd_dvd_right d r
  have hmn : m ∣ Module.finrank F K := dvd_trans hmd hdn
  set L0 := Nat.lcm d r
  have hL0n : L0 ∣ Module.finrank F K := Nat.lcm_dvd hdn hrn
  set trDE : K →ₗ[F] K := relTr F K L0 r
  have htrDE_mul : ∀ (μ : K), μ ∈ subF F K d → ∀ (u : K), u ∈ subF F K r →
      trDE (μ * u) = u * relTr F K d m μ := by
    intro μ hμ u hu
    rw [mul_comm, relTr_mul_left_of_mem_subF hu, relTr_lcm_eq_relTr_gcd hd0 hr0 hμ]
  constructor
  · intro hall
    -- Step 1: For every nonzero `u ∈ U`, there exists `μ ∈ D` with `μ * u ∈ V` and `relTr d m μ = 1`.
    have hex_mu : ∀ u ∈ U, u ≠ 0 → ∃ μ ∈ subF F K d, μ * u ∈ V ∧ relTr F K d m μ = 1 := by
      intro u hu hu0
      set Wu : Submodule F K :=
        subF F K d ⊓ V.comap (LinearMap.mulRight F u)
      set Im : Submodule F K := Wu.map (relTr F K d m)
      have hIm_le : Im ≤ subF F K m := by
        rintro _ ⟨μ, ⟨hμd, _⟩, rfl⟩
        rw [← relTr_lcm_eq_relTr_gcd hd0 hr0 hμd]
        -- Show `relTr d m μ ∈ subF m` directly!
        rw [relTr_lcm_eq_relTr_gcd hd0 hr0 hμd, mem_subF]
        change (∑ i ∈ Finset.range (d / m), μ ^ (Fintype.card F ^ (m * i))) ^ (Fintype.card F ^ m) =
          ∑ i ∈ Finset.range (d / m), μ ^ (Fintype.card F ^ (m * i))
        rw [pow_q_sum (F := F)]
        have hpow : ∀ i : ℕ, (μ ^ (Fintype.card F ^ (m * i))) ^ (Fintype.card F ^ m) =
            μ ^ (Fintype.card F ^ (m * (i + 1))) := fun i => by
          rw [← pow_mul, ← pow_add, ← Nat.mul_succ]
        simp_rw [hpow]
        have hdm_pos : 0 < d / m := Nat.div_pos (Nat.le_of_dvd hd0 hmd) hm0
        obtain ⟨t', ht'⟩ : ∃ t', d / m = t' + 1 := ⟨d / m - 1, by omega⟩
        rw [ht', Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.mul_zero, pow_zero, pow_one]
        have hμd' : μ ^ (Fintype.card F ^ d) = μ := hμd
        rw [← ht', Nat.mul_div_cancel' hmd, hμd', add_comm]
      have hIm_eq : Im = subF F K m := by
        by_contra hne
        have hlt : Im < subF F K m := lt_of_le_of_ne hIm_le hne
        let φ : subF F K m →ₗ[F] Module.Dual F Im :=
          { toFun := fun a =>
              { toFun := fun y => relTrToF F K m hm0 ⟨a.1 * y.1, subF_mul_mem a.2 (hIm_le y.2)⟩
                map_add' := fun y₁ y₂ => by
                  have hsub : (⟨a.1 * (y₁ + y₂).1, subF_mul_mem a.2 (hIm_le (y₁ + y₂).2)⟩ : subF F K m) =
                      ⟨a.1 * y₁.1, subF_mul_mem a.2 (hIm_le y₁.2)⟩ + ⟨a.1 * y₂.1, subF_mul_mem a.2 (hIm_le y₂.2)⟩ :=
                    Subtype.ext (mul_add a.1 y₁.1 y₂.1)
                  rw [hsub, map_add]
                map_smul' := fun c y => by
                  have hsub : (⟨a.1 * (c • y).1, subF_mul_mem a.2 (hIm_le (c • y).2)⟩ : subF F K m) =
                      c • ⟨a.1 * y.1, subF_mul_mem a.2 (hIm_le y.2)⟩ :=
                    Subtype.ext (mul_smul_comm c a.1 y.1)
                  rw [hsub, map_smul]; rfl }
            map_add' := fun a₁ a₂ => by
              ext y
              have hsub : (⟨(a₁ + a₂).1 * y.1, subF_mul_mem (a₁ + a₂).2 (hIm_le y.2)⟩ : subF F K m) =
                  ⟨a₁.1 * y.1, subF_mul_mem a₁.2 (hIm_le y.2)⟩ + ⟨a₂.1 * y.1, subF_mul_mem a₂.2 (hIm_le y.2)⟩ :=
                Subtype.ext (add_mul a₁.1 a₂.1 y.1)
              change relTrToF F K m hm0 _ = _
              rw [hsub, map_add]; rfl
            map_smul' := fun c a => by
              ext y
              have hsub : (⟨(c • a).1 * y.1, subF_mul_mem (c • a).2 (hIm_le y.2)⟩ : subF F K m) =
                  c • ⟨a.1 * y.1, subF_mul_mem a.2 (hIm_le y.2)⟩ :=
                Subtype.ext (smul_mul_assoc c a.1 y.1)
              change relTrToF F K m hm0 _ = _
              rw [hsub, map_smul]; rfl }
        have hker_pos : 0 < Module.finrank F (LinearMap.ker φ) := by
          have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
          have hle_im : Module.finrank F (LinearMap.range φ) ≤ Module.finrank F Im := by
            have := Submodule.finrank_le (LinearMap.range φ)
            rwa [Subspace.dual_finrank_eq] at this
          have hIm_lt : Module.finrank F Im < Module.finrank F (subF F K m) :=
            Submodule.finrank_lt_finrank_of_lt hlt
          omega
        have hker_ne : LinearMap.ker φ ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at hker_pos; omega
        obtain ⟨⟨a, ha_m⟩, ha_ker, ha0_sub⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have ha0 : a ≠ 0 := fun h => ha0_sub (Subtype.ext h)
        have ha_orth : ∀ μ ∈ Wu, relTr F K d 1 (a * μ) = 0 := by
          intro μ hμ
          rw [← relTr_comp_one hm0 hmd, relTr_mul_left_of_mem_subF ha_m]
          have h0 : φ ⟨a, ha_m⟩ ⟨relTr F K d m μ, ⟨μ, hμ, rfl⟩⟩ = 0 := by rw [LinearMap.mem_ker.mp ha_ker]; rfl
          change relTrToF F K m hm0 ⟨a * relTr F K d m μ, _⟩ = 0 at h0
          rw [← algebraMap_relTrToF hm0 ⟨a * relTr F K d m μ, subF_mul_mem ha_m (hIm_le ⟨μ, hμ, rfl⟩)⟩,
            h0, map_zero]
        -- Apply hypothesis to `a⁻¹ * u ∈ U \ {0}`!
        have hauU : a⁻¹ * u ∈ U := hUM a⁻¹ (subF_inv_mem ha_m) u hu
        obtain ⟨δ, hδd, hδV, hδ_tr⟩ := hall (a⁻¹ * u) hauU (mul_ne_zero (inv_ne_zero ha0) hu0)
        have hμ_Wu : a⁻¹ * δ ∈ Wu := by
          refine ⟨subF_mul_mem (subF_le_of_dvd hmd (subF_inv_mem ha_m)) hδd, ?_⟩
          show (a⁻¹ * δ) * u ∈ V
          rwa [show (a⁻¹ * δ) * u = δ * (a⁻¹ * u) by ring]
        have hzero := ha_orth (a⁻¹ * δ) hμ_Wu
        rw [mul_inv_cancel_left₀ ha0] at hzero
        exact hδ_tr hzero
      have h1_Im : (1 : K) ∈ Im := by rw [hIm_eq]; exact subF_one_mem m
      rcases h1_Im with ⟨μ, ⟨hμd, hμV⟩, htr1⟩
      exact ⟨μ, hμd, hμV, htr1⟩
    -- Step 2: `U ≤ (V ⊓ subF L0).map trDE`, hence `V ≤ subF L0` and `trDE|_V : V ≃ₗ[F] U`.
    have hU_le_map : U ≤ (V ⊓ subF F K L0).map trDE := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; exact Submodule.zero_mem _
      · obtain ⟨μ, hμd, hμV, htr1⟩ := hex_mu u hu hu0
        have hμu_L0 : μ * u ∈ subF F K L0 :=
          subF_mul_mem (subF_le_of_dvd (Nat.dvd_lcm_left d r) hμd)
            (subF_le_of_dvd (Nat.dvd_lcm_right d r) (hUE hu))
        refine ⟨μ * u, ⟨hμV, hμu_L0⟩, ?_⟩
        rw [htrDE_mul μ hμd u (hUE hu), htr1, mul_one]
    have hV_le_L0 : V ≤ subF F K L0 := by
      have h1 : Module.finrank F U ≤ Module.finrank F ((V ⊓ subF F K L0).map trDE) :=
        Submodule.finrank_mono hU_le_map
      have h2 : Module.finrank F ((V ⊓ subF F K L0).map trDE) ≤ Module.finrank F ↥(V ⊓ subF F K L0) :=
        Submodule.finrank_map_le _ _
      have h3 : Module.finrank F ↥(V ⊓ subF F K L0) ≤ Module.finrank F V :=
        Submodule.finrank_mono inf_le_left
      have heq : V ⊓ subF F K L0 = V := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
      rw [← heq]; exact inf_le_right
    have hV_map_eq : V.map trDE = U := by
      have hle_map : U ≤ V.map trDE := le_trans hU_le_map (Submodule.map_mono inf_le_left)
      have h2 : Module.finrank F (V.map trDE) ≤ Module.finrank F V := Submodule.finrank_map_le _ _
      have h1 : Module.finrank F U ≤ Module.finrank F (V.map trDE) := Submodule.finrank_mono hle_map
      exact (Submodule.eq_of_le_of_finrank_eq hle_map (by omega)).symm
    have htrDE_inj_V : ∀ v₁ ∈ V, ∀ v₂ ∈ V, trDE v₁ = trDE v₂ → v₁ = v₂ := by
      let fV : V →ₗ[F] U :=
        { toFun := fun v => ⟨trDE v.1, by rw [← hV_map_eq]; exact ⟨v.1, v.2, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (map_add trDE a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul trDE c a.1) }
      have hsurj : Function.Surjective fV := by
        intro ⟨u, hu⟩
        rw [← hV_map_eq] at hu
        rcases hu with ⟨v, hv, hvu⟩
        exact ⟨⟨v, hv⟩, Subtype.ext hvu⟩
      have hinj : Function.Injective fV :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mpr hsurj
      intro v₁ hv₁ v₂ hv₂ heq
      exact congrArg Subtype.val (@hinj ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ (Subtype.ext heq))
    -- Step 3: For any `u, v ∈ U \ {0}` with `v ∉ M * u`, `μ_u = μ_v`!
    have hmu_eq : ∀ u ∈ U, u ≠ 0 → ∀ v ∈ U, v ≠ 0 →
        (∀ a ∈ subF F K m, v ≠ a * u) →
        ∀ μ₁ ∈ subF F K d, μ₁ * u ∈ V → relTr F K d m μ₁ = 1 →
        ∀ μ₂ ∈ subF F K d, μ₂ * v ∈ V → relTr F K d m μ₂ = 1 →
        μ₁ = μ₂ := by
      intro u hu hu0 v hv hv0 hnotM μ₁ hμ₁d hμ₁V htr₁ μ₂ hμ₂d hμ₂V htr₂
      have huv0 : u + v ≠ 0 := by
        intro h0
        have heq : v = (1 : K) * u := by rw [one_mul]; exact ((add_eq_zero_iff_eq_K F u v).mp h0).symm
        exact hnotM 1 (subF_one_mem m) heq
      obtain ⟨μ₃, hμ₃d, hμ₃V, htr₃⟩ := hex_mu (u + v) (Submodule.add_mem U hu hv) huv0
      have htr_eq : trDE (μ₃ * (u + v)) = trDE (μ₁ * u + μ₂ * v) := by
        rw [map_add, htrDE_mul μ₃ hμ₃d (u + v) (hUE (Submodule.add_mem U hu hv)),
          htrDE_mul μ₁ hμ₁d u (hUE hu), htrDE_mul μ₂ hμ₂d v (hUE hv), htr₃, htr₁, htr₂,
          mul_one, mul_one, mul_one]
      have hV_eq := htrDE_inj_V _ hμ₃V _ (Submodule.add_mem V hμ₁V hμ₂V) htr_eq
      have hrel : (μ₃ + μ₁) * u = (μ₃ + μ₂) * v := by
        have h0 : (μ₃ + μ₁) * u + (μ₃ + μ₂) * v = 0 := by
          calc (μ₃ + μ₁) * u + (μ₃ + μ₂) * v = μ₃ * (u + v) + (μ₁ * u + μ₂ * v) := by ring
            _ = 0 := by rw [hV_eq, add_self_K F]
        exact (add_eq_zero_iff_eq_K F _ _).mp h0
      have h32 : μ₃ = μ₂ := by
        by_contra hne
        have hnz : μ₃ + μ₂ ≠ 0 := fun h0 => hne ((add_eq_zero_iff_eq_K F _ _).mp h0)
        set a := (μ₃ + μ₂)⁻¹ * (μ₃ + μ₁)
        have ha_d : a ∈ subF F K d := subF_mul_mem (subF_inv_mem (Submodule.add_mem _ hμ₃d hμ₂d))
          (Submodule.add_mem _ hμ₃d hμ₁d)
        have hv_au : v = a * u := by
          rw [mul_assoc, hrel, inv_mul_cancel_left₀ hnz]
        have ha_r : a ∈ subF F K r := by
          have : a = v * u⁻¹ := by rw [hv_au, mul_inv_cancel_right₀ hu0]
          rw [this]; exact subF_mul_mem (hUE hv) (subF_inv_mem (hUE hu))
        have ha_m : a ∈ subF F K m := by
          rw [← subF_inf_eq_gcd]; exact ⟨ha_d, ha_r⟩
        exact hnotM a ha_m hv_au
      have h21 : (μ₂ + μ₁) * u = 0 := by rwa [h32, add_self_K F, zero_mul] at hrel
      have h21' : μ₂ + μ₁ = 0 := (mul_eq_zero.mp h21).resolve_right hu0
      exact ((add_eq_zero_iff_eq_K F _ _).mp h21').symm
    -- Step 4: Pick `u₀ ∈ U \ {0}`, set `lam = μ_{u₀}`, and show `V = lam * U`.
    have hU_ne : U ≠ ⊥ := by intro h; rw [h, finrank_bot] at hU_big; omega
    obtain ⟨u₀, hu₀, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU_ne
    obtain ⟨lam, hlam_d, hlam_V, hlam_tr⟩ := hex_mu u₀ hu₀ hu₀0
    -- Since `dim U > m = dim (M * u₀)`, there exists `w₀ ∈ U` outside `M * u₀`.
    have hex_w0 : ∃ w₀ ∈ U, ∀ a ∈ subF F K m, w₀ ≠ a * u₀ := by
      set Mu₀ : Submodule F K := (subF F K m).map (LinearMap.mulRight F u₀)
      have hdim_Mu₀ : Module.finrank F Mu₀ = m := by
        have h1 : Module.finrank F Mu₀ = Module.finrank F (subF F K m) :=
          (Submodule.equivMapOfInjective (LinearMap.mulRight F u₀) (mul_left_injective₀ hu₀0)
            (subF F K m)).finrank_eq.symm
        rw [h1, finrank_subF_of_dvd hm0 hmn]
      have hnot_le : ¬ U ≤ Mu₀ := by
        intro hle
        have := Submodule.finrank_mono hle
        omega
      obtain ⟨w₀, hw₀U, hw₀_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      refine ⟨w₀, hw₀U, fun a ha heq => hw₀_not ?_⟩
      exact ⟨a, ha, heq.symm⟩
    obtain ⟨w₀, hw₀U, hw₀_not⟩ := hex_w0
    have hw₀0 : w₀ ≠ 0 := fun h => hw₀_not 0 (Submodule.zero_mem _) (by rw [h, zero_mul])
    have hlam_all : ∀ u ∈ U, lam * u ∈ V := by
      intro u hu
      by_cases hu0 : u = 0
      · subst hu0; rw [mul_zero]; exact Submodule.zero_mem V
      · obtain ⟨μ, hμd, hμV, hμtr⟩ := hex_mu u hu hu0
        by_cases huM : ∀ a ∈ subF F K m, u ≠ a * u₀
        · have heq := hmu_eq u₀ hu₀ hu₀0 u hu hu0 huM lam hlam_d hlam_V hlam_tr μ hμd hμV hμtr
          rwa [heq]
        · push Not at huM
          rcases huM with ⟨a, ha_m, rfl⟩
          have ha0 : a ≠ 0 := fun h => hu0 (by rw [h, zero_mul])
          have hw₀_not_au : ∀ b ∈ subF F K m, w₀ ≠ b * (a * u₀) := by
            intro b hb heq
            exact hw₀_not (b * a) (subF_mul_mem hb ha_m) (by rwa [mul_assoc])
          obtain ⟨μw, hμwd, hμwV, hμwtr⟩ := hex_mu w₀ hw₀U hw₀0
          have h1 := hmu_eq u₀ hu₀ hu₀0 w₀ hw₀U hw₀0 hw₀_not lam hlam_d hlam_V hlam_tr μw hμwd hμwV hμwtr
          have h2 := hmu_eq (a * u₀) hu hu0 w₀ hw₀U hw₀0 hw₀_not_au μ hμd hμV hμtr μw hμwd hμwV hμwtr
          rwa [h1, ← h2]
    have hlam0 : lam ≠ 0 := by intro h0; rw [h0, map_zero] at hlam_tr; exact zero_ne_one hlam_tr
    refine ⟨lam, hlam_d, hlam_tr, ?_⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨u, hu, rfl⟩; exact hlam_all u hu
    · rw [(Submodule.equivMapOfInjective (LinearMap.mulLeft F lam) (mul_right_injective₀ hlam0) U).finrank_eq.symm, hdim]
  · rintro ⟨lam, hlam_d, hlam_tr, rfl⟩ u hu _
    -- Pick `a ∈ subF m` with `relTr m 1 a = 1` (by nondegeneracy of `relTr m 1` on `subF m`!).
    have hex_a : ∃ a ∈ subF F K m, relTr F K m 1 a = 1 := by
      have hex_nz : ∃ b ∈ subF F K m, relTr F K m 1 b ≠ 0 := by
        by_contra hall0; push Not at hall0
        have h10 := relTr_nondegenerate_subF hm0 hmn (subF_one_mem m)
          (fun b hb => by rw [one_mul]; exact hall0 b hb)
        exact one_ne_zero h10
      obtain ⟨b, hb_m, htr_b⟩ := hex_nz
      have htr_sub1 : relTr F K m 1 b ∈ subF F K 1 := relTr_mem_subF_one hm0 hb_m
      obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp (subF_inv_mem htr_sub1)
      refine ⟨(relTr F K m 1 b)⁻¹ * b, subF_mul_mem (subF_le_of_dvd (one_dvd m) (subF_inv_mem htr_sub1)) hb_m, ?_⟩
      rw [← hc, ← Algebra.smul_def, map_smul, Algebra.smul_def, hc, inv_mul_cancel₀ htr_b]
    obtain ⟨a, ha_m, ha_tr⟩ := hex_a
    refine ⟨a * lam, subF_mul_mem (subF_le_of_dvd hmd ha_m) hlam_d, ?_, ?_⟩
    · refine ⟨a * u, hUM a ha_m u hu, ?_⟩
      change lam * (a * u) = (a * lam) * u; ring
    · rw [← relTr_comp_one hm0 hmd, relTr_mul_left_of_mem_subF ha_m, hlam_tr, mul_one, ha_tr]
      exact one_ne_zero

omit [Fintype F] [CharP F 2] [Fintype K] in
private lemma exists_dual_apply_eq_one {M : Type*} [AddCommGroup M] [Module F M]
    {x : M} (hx : x ≠ 0) : ∃ f : Module.Dual F M, f x = 1 := by
  have hinj : Function.Injective (LinearMap.toSpanSingleton F M x) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    exact (smul_eq_zero.mp hc).resolve_right hx
  let e := LinearEquiv.ofInjective (LinearMap.toSpanSingleton F M x) hinj
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range (LinearMap.toSpanSingleton F M x))
  refine ⟨e.symm.toLinearMap.comp (Submodule.projectionOnto _ W hW), ?_⟩
  have hx_mem : x ∈ LinearMap.range (LinearMap.toSpanSingleton F M x) := ⟨1, one_smul F x⟩
  change e.symm (Submodule.projectionOnto _ W hW
    (⟨x, hx_mem⟩ : LinearMap.range (LinearMap.toSpanSingleton F M x))) = 1
  rw [Submodule.projectionOnto_apply_left hW ⟨x, hx_mem⟩]
  apply e.injective
  rw [e.apply_symm_apply]
  exact Subtype.ext (one_smul F x).symm

/-! ### Theorem 8 (`singular_rank_2` in arXiv:2612.46533) -/

lemma perm_singular_rank_two_iff_proof
    (k : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (h3n : 3 ∣ Module.finrank F K)
    (A L : K →ₗ[F] K)
    (hA : ∀ x : K, A x = x + x ^ Fintype.card F + x ^ (Fintype.card F ^ 2))
    (hLrank : Module.finrank F (LinearMap.range L) = 2)
    (α₁ α₂ β₁ β₂ : K)
    (hβind : LinearIndependent F ![β₁, β₂])
    (hL : ∀ x : K, L x =
      β₁ * (∑ i ∈ Finset.range (Module.finrank F K), (α₁ * x) ^ (Fintype.card F ^ i)) +
      β₂ * (∑ i ∈ Finset.range (Module.finrank F K), (α₂ * x) ^ (Fintype.card F ^ i))) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K)) ∧
      IsCompl (LinearMap.range A) (LinearMap.range L) ∧
      ((¬ 3 ∣ k ∧
        ∃ lam : K,
          lam ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = lam ∧
          (∑ i ∈ Finset.range (Module.finrank F K), lam ^ (Fintype.card F ^ i)) = 1 ∧
          (Submodule.span F ({α₁, α₂} : Set K) : Set K) =
            {v : K | ∃ u : K, u + u ^ Fintype.card F + u ^ (Fintype.card F ^ 2) = 0 ∧ v = lam * u}) ∨
       (3 ∣ k ∧
        α₁ ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = α₁ ∧
        α₂ ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = α₂ ∧
        LinearIndependent F
          ![(1 : K),
            ∑ i ∈ Finset.range (Module.finrank F K / 3), α₁ ^ (Fintype.card F ^ (3 * i)),
            ∑ i ∈ Finset.range (Module.finrank F K / 3), α₂ ^ (Fintype.card F ^ (3 * i))])) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  set d := Nat.gcd k n
  set e := q ^ k + 1
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left n hk0
  have hdn : d ∣ n := Nat.gcd_dvd_right k n
  have hkerA : LinearMap.ker A = kerT F K := by
    ext x; rw [LinearMap.mem_ker, hA x, mem_kerT]
  have hnullA : Module.finrank F (LinearMap.ker A) = 2 := by
    rw [hkerA, finrank_kerT h3n]
  -- Compute `orth (ker L) = span {α₁, α₂}`!
  have horth_kerL : orth F K (LinearMap.ker L) = Submodule.span F ({α₁, α₂} : Set K) := by
    have hker_eq : LinearMap.ker L = orth F K (Submodule.span F ({α₁, α₂} : Set K)) := by
      ext x
      rw [LinearMap.mem_ker, hL x, mem_orth]
      have htr1 : (∑ i ∈ Finset.range n, (α₁ * x) ^ (q ^ i)) = trSum F K 1 (α₁ * x) := (trSum_one_apply _).symm
      have htr2 : (∑ i ∈ Finset.range n, (α₂ * x) ^ (q ^ i)) = trSum F K 1 (α₂ * x) := (trSum_one_apply _).symm
      rw [htr1, htr2, trSum_one_eq_algebraMap_trace, trSum_one_eq_algebraMap_trace]
      constructor
      · intro h0 u hu
        have hboth : Algebra.trace F K (α₁ * x) = 0 ∧ Algebra.trace F K (α₂ * x) = 0 := by
          have hlin : Algebra.trace F K (α₁ * x) • β₁ + Algebra.trace F K (α₂ * x) • β₂ = 0 := by
            rw [Algebra.smul_def, Algebra.smul_def, mul_comm _ β₁, mul_comm _ β₂]; exact h0
          have hsum : (∑ i : Fin 2, (![Algebra.trace F K (α₁ * x), Algebra.trace F K (α₂ * x)] i) • ![β₁, β₂] i) = 0 := by
            simpa [Fin.sum_univ_two] using hlin
          have hzero := Fintype.linearIndependent_iff.mp hβind _ hsum
          exact ⟨hzero 0, hzero 1⟩
        rw [Submodule.mem_span_pair] at hu
        rcases hu with ⟨c₁, c₂, rfl⟩
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, map_add, map_smul, map_smul,
          trSum_one_eq_algebraMap_trace, trSum_one_eq_algebraMap_trace, hboth.1, hboth.2]
        simp
      · intro hall
        have h1 : trSum F K 1 (α₁ * x) = 0 := hall α₁ (Submodule.subset_span (Or.inl rfl))
        have h2 : trSum F K 1 (α₂ * x) = 0 := hall α₂ (Submodule.subset_span (Or.inr rfl))
        rw [← trSum_one_eq_algebraMap_trace, ← trSum_one_eq_algebraMap_trace, h1, h2, mul_zero, mul_zero, add_zero]
    rw [hker_eq, orth_orth]
  have hdim_span : Module.finrank F (Submodule.span F ({α₁, α₂} : Set K)) = 2 := by
    have h1 := finrank_orth (F := F) (K := K) (LinearMap.ker L)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    rw [horth_kerL] at h1
    omega
  -- Reduce via `perm_minimal_rank_iff` + `not_perm_of_even_quot_and_singular_proof`.
  have hstep1 : Function.Bijective (fun x : K => A x + L (x ^ e)) ↔
      Odd (n / d) ∧ IsCompl (LinearMap.range A) (LinearMap.range L) ∧
      ∀ u ∈ kerT F K, u ≠ 0 →
        ∃ δ ∈ subF F K d, δ * (u ^ e)⁻¹ ∈ Submodule.span F ({α₁, α₂} : Set K) ∧ trSum F K 1 δ ≠ 0 := by
    rw [perm_minimal_rank_iff k hk0 hkn A L (by omega)]
    constructor
    · rintro ⟨hcompl, hall⟩
      have hodd : Odd (n / d) := by
        by_contra hnot
        have hev : Even (n / d) := Nat.not_odd_iff_even.mp hnot
        exact not_perm_of_even_quot_and_singular_proof k hk0 hkn A L hev (by omega)
          ((perm_minimal_rank_iff k hk0 hkn A L (by omega)).mpr ⟨hcompl, hall⟩)
      refine ⟨hodd, hcompl, fun u hu hu0 => ?_⟩
      have hAu : A u = 0 := by rw [← LinearMap.mem_ker, hkerA]; exact hu
      obtain ⟨δ, hδd, hδ_orth, htr⟩ := hall u hu0 hAu
      rw [horth_kerL] at hδ_orth
      exact ⟨δ, hδd, hδ_orth, htr⟩
    · rintro ⟨_, hcompl, hall⟩
      refine ⟨hcompl, fun u hu0 hAu => ?_⟩
      have hu : u ∈ kerT F K := by rw [← hkerA, LinearMap.mem_ker]; exact hAu
      obtain ⟨δ, hδd, hδ_span, htr⟩ := hall u hu hu0
      rw [← horth_kerL] at hδ_span
      exact ⟨δ, hδd, hδ_span, htr⟩
  rw [hstep1]
  refine and_congr_right fun hodd => and_congr_right fun _ => ?_
  by_cases h3k : 3 ∣ k
  · simp only [h3k, not_true_eq_false, false_and, true_and, false_or]
    -- `3 ∣ k`: `ker T ⊆ subF 3 ⊆ subF d`, and on `ker T`, `u^e = u^2`, so `u ↦ (u^e)⁻¹` permutes `ker T \ {0}`!
    have h3d : 3 ∣ d := Nat.dvd_gcd h3k h3n
    have hkerT_le_d : kerT F K ≤ subF F K d := le_trans kerT_le_subF3 (subF_le_of_dvd h3d)
    have hue_sq : ∀ u ∈ kerT F K, u ^ e = u ^ 2 := by
      intro u hu
      have hu3 : u ∈ subF F K 3 := kerT_le_subF3 hu
      have huqk : u ^ (q ^ k) = u := subF_le_of_dvd h3k hu3
      dsimp only [e]; rw [pow_succ, huqk, sq]
    have hsq_kerT : ∀ u ∈ kerT F K, u ^ 2 ∈ kerT F K := by
      intro u hu
      rw [mem_kerT]
      have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
      have hsq := congrArg (· ^ 2) huT
      rw [zero_pow (by decide : 2 ≠ 0), show (2 : ℕ) = 2 ^ 1 by norm_num,
        pow_two_add_K F 1, pow_two_add_K F 1] at hsq
      simp only [pow_one] at hsq
      have hp : ∀ t : ℕ, (u ^ 2) ^ t = (u ^ t) ^ 2 := fun t => by rw [← pow_mul, mul_comm, pow_mul]
      rw [hp, hp]; exact hsq
    have hsq_bij_kerT : ∀ u ∈ kerT F K, ∃ w ∈ kerT F K, w ^ 2 = u := by
      let g : kerT F K → kerT F K := fun u => ⟨u.1 ^ 2, hsq_kerT u.1 u.2⟩
      have hginj : Function.Injective g := fun a b hab =>
        Subtype.ext ((pow_two_bijective F).1 (congrArg Subtype.val hab))
      have hgsurj : Function.Surjective g := (Finite.injective_iff_surjective).mp hginj
      intro u hu
      obtain ⟨⟨w, hw⟩, hgw⟩ := hgsurj ⟨u, hu⟩
      exact ⟨w, hw, congrArg Subtype.val hgw⟩
    -- Rewrite the condition as: `∀ u ∈ ker T \ {0}, ∃ v ∈ span{α₁, α₂} ∩ subF d, trSum 1 (u * v) ≠ 0`!
    have hcond_eq :
        (∀ u ∈ kerT F K, u ≠ 0 → ∃ δ ∈ subF F K d,
          δ * (u ^ e)⁻¹ ∈ Submodule.span F ({α₁, α₂} : Set K) ∧ trSum F K 1 δ ≠ 0) ↔
        ∀ u ∈ kerT F K, u ≠ 0 → ∃ v ∈ Submodule.span F ({α₁, α₂} : Set K) ⊓ subF F K d,
          trSum F K 1 (u * v) ≠ 0 := by
      constructor
      · intro h u hu hu0
        obtain ⟨w, hw, hw2⟩ := hsq_bij_kerT u hu
        have hw0 : w ≠ 0 := fun h0 => hu0 (by rw [← hw2, h0, zero_pow (by decide : 2 ≠ 0)])
        obtain ⟨δ, hδd, hδsp, htr⟩ := h w hw hw0
        have hwe : w ^ e = u := by rw [hue_sq w hw, hw2]
        rw [hwe] at hδsp
        refine ⟨δ * u⁻¹, ⟨hδsp, subF_mul_mem hδd (subF_inv_mem (hkerT_le_d hu))⟩, ?_⟩
        rwa [mul_comm, inv_mul_cancel_right₀ hu0]
      · intro h u hu hu0
        have hu2 : u ^ 2 ∈ kerT F K := hsq_kerT u hu
        obtain ⟨v, ⟨hv_sp, hv_d⟩, htr⟩ := h (u ^ 2) hu2 (pow_ne_zero 2 hu0)
        refine ⟨u ^ 2 * v, subF_mul_mem (hkerT_le_d hu2) hv_d, ?_, htr⟩
        rw [hue_sq u hu, mul_comm (u ^ 2 * v), inv_mul_cancel_left₀ (pow_ne_zero 2 hu0)]
        exact hv_sp
    rw [hcond_eq]
    -- Since `dim(ker T) = 2 = dim(span {α₁, α₂})`, nondegeneracy on left ↔ `span {α₁, α₂} ≤ subF d` and
    -- `trSum 3 (α₁), trSum 3 (α₂), 1` are `F`-linearly independent!
    have htr_3_eq : ∀ u ∈ kerT F K, ∀ v ∈ subF F K d,
        trSum F K 1 (u * v) = relTr F K 3 1 (u * trSum F K 3 v) := by
      intro u hu v _
      rw [← relTr_trSum (m := 1) (r := 3) (by decide) (one_dvd 3) h3n,
        trSum_mul_left_of_mem_subF (kerT_le_subF3 hu)]
    have htr3_kerT_orth : ∀ w ∈ subF F K 3,
        (∀ u ∈ kerT F K, relTr F K 3 1 (u * w) = 0) ↔ w ∈ subF F K 1 := by
      intro w hw3
      constructor
      · intro hall0
        -- `w` lies in `orth_{subF 3}(ker T)`, which contains `subF 1` of dim 1; by dim counting `orth = subF 1`!
        let ψ : subF F K 3 →ₗ[F] Module.Dual F (kerT F K) :=
          { toFun := fun x =>
              { toFun := fun u => relTrToF F K 3 (by decide) ⟨u.1 * x.1, subF_mul_mem (kerT_le_subF3 u.2) x.2⟩
                map_add' := fun u₁ u₂ => by
                  have hsub : (⟨(u₁ + u₂).1 * x.1, subF_mul_mem (kerT_le_subF3 (u₁ + u₂).2) x.2⟩ : subF F K 3) =
                      ⟨u₁.1 * x.1, subF_mul_mem (kerT_le_subF3 u₁.2) x.2⟩ +
                      ⟨u₂.1 * x.1, subF_mul_mem (kerT_le_subF3 u₂.2) x.2⟩ := Subtype.ext (add_mul u₁.1 u₂.1 x.1)
                  rw [hsub, map_add]
                map_smul' := fun c u => by
                  have hsub : (⟨(c • u).1 * x.1, subF_mul_mem (kerT_le_subF3 (c • u).2) x.2⟩ : subF F K 3) =
                      c • ⟨u.1 * x.1, subF_mul_mem (kerT_le_subF3 u.2) x.2⟩ := Subtype.ext (smul_mul_assoc c u.1 x.1)
                  rw [hsub, map_smul]; rfl }
            map_add' := fun x₁ x₂ => by
              ext u
              have hsub : (⟨u.1 * (x₁ + x₂).1, subF_mul_mem (kerT_le_subF3 u.2) (x₁ + x₂).2⟩ : subF F K 3) =
                  ⟨u.1 * x₁.1, subF_mul_mem (kerT_le_subF3 u.2) x₁.2⟩ +
                  ⟨u.1 * x₂.1, subF_mul_mem (kerT_le_subF3 u.2) x₂.2⟩ := Subtype.ext (mul_add u.1 x₁.1 x₂.1)
              change relTrToF F K 3 (by decide) _ = _
              rw [hsub, map_add]; rfl
            map_smul' := fun c x => by
              ext u
              have hsub : (⟨u.1 * (c • x).1, subF_mul_mem (kerT_le_subF3 u.2) (c • x).2⟩ : subF F K 3) =
                  c • ⟨u.1 * x.1, subF_mul_mem (kerT_le_subF3 u.2) x.2⟩ := Subtype.ext (mul_smul_comm c u.1 x.1)
              change relTrToF F K 3 (by decide) _ = _
              rw [hsub, map_smul]; rfl }
        have hker_ψ_le : ∀ x : subF F K 3, x ∈ LinearMap.ker ψ ↔ ∀ u ∈ kerT F K, relTr F K 3 1 (u * x.1) = 0 := by
          intro x
          constructor
          · intro hx u hu
            have h0 : ψ x ⟨u, hu⟩ = 0 := by rw [LinearMap.mem_ker.mp hx]; rfl
            change relTrToF F K 3 (by decide) ⟨u * x.1, subF_mul_mem (kerT_le_subF3 hu) x.2⟩ = 0 at h0
            rw [← algebraMap_relTrToF (by decide : 0 < 3) ⟨u * x.1, subF_mul_mem (kerT_le_subF3 hu) x.2⟩, h0, map_zero]
          · intro hallx
            ext ⟨u, hu⟩
            apply FaithfulSMul.algebraMap_injective F K
            rw [LinearMap.zero_apply, map_zero]
            exact (algebraMap_relTrToF (by decide : 0 < 3) ⟨u * x.1, subF_mul_mem (kerT_le_subF3 hu) x.2⟩).trans (hallx u hu)
        let S1 : Submodule F (subF F K 3) := (subF F K 1).comap (subF F K 3).subtype
        have hS1_le : S1 ≤ LinearMap.ker ψ := by
          intro x hx
          rw [hker_ψ_le]
          intro u hu
          have hx1 : x.1 ∈ subF F K 1 := hx
          rw [mul_comm, relTr_mul_left_of_mem_subF (m := 1) hx1]
          have hu0 : relTr F K 3 1 u = 0 := hu
          rw [hu0, mul_zero]
        have hdim_S1 : Module.finrank F S1 = 1 := by
          let e1 : S1 ≃ₗ[F] subF F K 1 :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, subF_le_of_dvd (one_dvd 3) x.2⟩, x.2⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          rw [e1.finrank_eq, finrank_subF_of_dvd (by decide) (one_dvd _)]
        have hker_dim_le1 : Module.finrank F (LinearMap.ker ψ) ≤ 1 := by
          let η : subF F K 3 →ₗ[F] Module.Dual F (subF F K 3) :=
            { toFun := fun x =>
                { toFun := fun y => relTrToF F K 3 (by decide) ⟨y.1 * x.1, subF_mul_mem y.2 x.2⟩
                  map_add' := fun y₁ y₂ => by
                    have hsub : (⟨(y₁ + y₂).1 * x.1, subF_mul_mem (y₁ + y₂).2 x.2⟩ : subF F K 3) =
                        ⟨y₁.1 * x.1, subF_mul_mem y₁.2 x.2⟩ + ⟨y₂.1 * x.1, subF_mul_mem y₂.2 x.2⟩ :=
                      Subtype.ext (add_mul y₁.1 y₂.1 x.1)
                    rw [hsub, map_add]
                  map_smul' := fun c y => by
                    have hsub : (⟨(c • y).1 * x.1, subF_mul_mem (c • y).2 x.2⟩ : subF F K 3) =
                        c • ⟨y.1 * x.1, subF_mul_mem y.2 x.2⟩ := Subtype.ext (smul_mul_assoc c y.1 x.1)
                    rw [hsub, map_smul]; rfl }
              map_add' := fun x₁ x₂ => by
                ext y
                have hsub : (⟨y.1 * (x₁ + x₂).1, subF_mul_mem y.2 (x₁ + x₂).2⟩ : subF F K 3) =
                    ⟨y.1 * x₁.1, subF_mul_mem y.2 x₁.2⟩ + ⟨y.1 * x₂.1, subF_mul_mem y.2 x₂.2⟩ :=
                  Subtype.ext (mul_add y.1 x₁.1 x₂.1)
                change relTrToF F K 3 (by decide) _ = _
                rw [hsub, map_add]; rfl
              map_smul' := fun c x => by
                ext y
                have hsub : (⟨y.1 * (c • x).1, subF_mul_mem y.2 (c • x).2⟩ : subF F K 3) =
                    c • ⟨y.1 * x.1, subF_mul_mem y.2 x.2⟩ := Subtype.ext (mul_smul_comm c y.1 x.1)
                change relTrToF F K 3 (by decide) _ = _
                rw [hsub, map_smul]; rfl }
          have hη_inj : Function.Injective η := by
            rw [injective_iff_map_eq_zero]
            intro x hx
            apply Subtype.ext
            apply relTr_nondegenerate_subF (m := 3) (by decide) h3n x.2
            intro b hb
            rw [mul_comm]
            have h0 : η x ⟨b, hb⟩ = 0 := by rw [hx]; rfl
            change relTrToF F K 3 (by decide) ⟨b * x.1, subF_mul_mem hb x.2⟩ = 0 at h0
            rw [← algebraMap_relTrToF (by decide : 0 < 3) ⟨b * x.1, subF_mul_mem hb x.2⟩, h0, map_zero]
          have hη_surj : Function.Surjective η :=
            (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq).symm).mp hη_inj
          have hψ_surj : Function.Surjective ψ := by
            intro f
            set K3 : Submodule F (subF F K 3) := (kerT F K).comap (subF F K 3).subtype
            obtain ⟨C3, hC3⟩ := Submodule.exists_isCompl K3
            let toKerT : K3 →ₗ[F] kerT F K :=
              { toFun := fun y => ⟨y.1.1, y.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            let g : Module.Dual F (subF F K 3) :=
              (f.comp toKerT).comp (Submodule.projectionOnto K3 C3 hC3)
            obtain ⟨x, hx⟩ := hη_surj g
            refine ⟨x, ?_⟩
            ext ⟨u, hu⟩
            have h1 : ψ x ⟨u, hu⟩ = η x ⟨u, kerT_le_subF3 hu⟩ := rfl
            rw [h1, hx]
            change f (toKerT (Submodule.projectionOnto K3 C3 hC3 (⟨⟨u, kerT_le_subF3 hu⟩, hu⟩ : K3))) = f ⟨u, hu⟩
            rw [Submodule.projectionOnto_apply_left hC3 ⟨⟨u, kerT_le_subF3 hu⟩, hu⟩]; rfl
          have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
          rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Subspace.dual_finrank_eq,
            finrank_kerT h3n, finrank_subF_of_dvd (by decide) h3n] at hrn_ψ
          omega
        have hS1_eq : S1 = LinearMap.ker ψ :=
          Submodule.eq_of_le_of_finrank_eq hS1_le (by have := Submodule.finrank_mono hS1_le; omega)
        have hw_ker : (⟨w, hw3⟩ : subF F K 3) ∈ LinearMap.ker ψ := (hker_ψ_le _).mpr hall0
        rw [← hS1_eq] at hw_ker
        exact hw_ker
      · intro hw1 u hu
        rw [mul_comm, relTr_mul_left_of_mem_subF (m := 1) hw1]
        have hu0 : relTr F K 3 1 u = 0 := hu
        rw [hu0, mul_zero]
    -- Now prove the `↔` for `3 ∣ k`!
    set V := Submodule.span F ({α₁, α₂} : Set K)
    set Vd := V ⊓ subF F K d
    -- Define the bilinear pairing `ker T →ₗ[F] Dual F Vd` via `Algebra.trace F K (u * v)`.
    let pair : kerT F K →ₗ[F] Module.Dual F Vd :=
      { toFun := fun u =>
          { toFun := fun v => Algebra.trace F K (u.1 * v.1)
            map_add' := fun a b => by simp [mul_add, map_add]
            map_smul' := fun c a => by simp [map_smul] }
        map_add' := fun a b => by ext v; simp [add_mul, map_add]
        map_smul' := fun c a => by ext v; simp [map_smul] }
    have hpair_inj_iff :
        (∀ u ∈ kerT F K, u ≠ 0 → ∃ v ∈ Vd, trSum F K 1 (u * v) ≠ 0) ↔ Function.Injective pair := by
      rw [injective_iff_map_eq_zero]
      constructor
      · intro h ⟨u, hu⟩ hpu
        apply Subtype.ext
        by_contra hu0
        obtain ⟨v, hv, htr⟩ := h u hu hu0
        apply htr
        rw [trSum_one_eq_algebraMap_trace]
        have h0 : pair ⟨u, hu⟩ ⟨v, hv⟩ = 0 := by rw [hpu]; rfl
        change Algebra.trace F K (u * v) = 0 at h0
        rw [h0, map_zero]
      · intro hinj u hu hu0
        by_contra hall0; push Not at hall0
        have hpu : pair ⟨u, hu⟩ = 0 := by
          ext ⟨v, hv⟩
          apply FaithfulSMul.algebraMap_injective F K
          rw [LinearMap.zero_apply, map_zero]
          change algebraMap F K (Algebra.trace F K (u * v)) = 0
          rw [← trSum_one_eq_algebraMap_trace]
          exact hall0 v hv
        exact hu0 (congrArg Subtype.val (hinj ⟨u, hu⟩ hpu))
    rw [hpair_inj_iff]
    constructor
    · intro hinj
      have hdim_Vd_ge : 2 ≤ Module.finrank F Vd := by
        have h1 : Module.finrank F (kerT F K) ≤ Module.finrank F (Module.Dual F Vd) :=
          LinearMap.finrank_le_finrank_of_injective hinj
        rw [finrank_kerT h3n, Subspace.dual_finrank_eq] at h1
        exact h1
      have hdim_Vd_le : Module.finrank F Vd ≤ 2 :=
        le_trans (Submodule.finrank_mono (inf_le_left : Vd ≤ V)) (le_of_eq hdim_span)
      have hV_le_d : V ≤ subF F K d := by
        have heq : Vd = V := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        rw [← heq]; exact inf_le_right
      have hα₁d : α₁ ∈ subF F K d := hV_le_d (Submodule.subset_span (Or.inl rfl))
      have hα₂d : α₂ ∈ subF F K d := hV_le_d (Submodule.subset_span (Or.inr rfl))
      refine ⟨hα₁d, hα₂d, ?_⟩
      -- Since `dim(ker T) = dim(Dual Vd) = 2`, `pair` is bijective, so its right radical is `0`!
      have hsurj : Function.Surjective pair :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [finrank_kerT h3n, Subspace.dual_finrank_eq]; omega)).mp hinj
      have hright_rad : ∀ v ∈ V, (∀ u ∈ kerT F K, trSum F K 1 (u * v) = 0) → v = 0 := by
        intro v hv hall0
        by_contra hv0
        have hv_Vd : v ∈ Vd := ⟨hv, hV_le_d hv⟩
        -- Build linear functional `f : Dual F Vd` with `f ⟨v, hv_Vd⟩ = 1`!
        have hv_ne : (⟨v, hv_Vd⟩ : Vd) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
        obtain ⟨f, hf_v⟩ := exists_dual_apply_eq_one (F := F) hv_ne
        obtain ⟨⟨u, hu⟩, hpu⟩ := hsurj f
        have h0 : f ⟨v, hv_Vd⟩ = 0 := by
          rw [← hpu]
          change Algebra.trace F K (u * v) = 0
          apply FaithfulSMul.algebraMap_injective F K
          rw [map_zero, ← trSum_one_eq_algebraMap_trace]
          exact hall0 u hu
        rw [hf_v] at h0; exact one_ne_zero h0
      -- Deduce `LinearIndependent F ![1, trSum 3 α₁, trSum 3 α₂]`.
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
      set v := g 1 • α₁ + g 2 • α₂
      have hv_V : v ∈ V := Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
      have htr3_v : trSum F K 3 v = algebraMap F K (g 0) := by
        have h1 : trSum F K 3 v = g 1 • trSum F K 3 α₁ + g 2 • trSum F K 3 α₂ := by
          simp only [v, map_add, map_smul]
        rw [h1]
        have hadd : g 0 • (1 : K) + (g 1 • trSum F K 3 α₁ + g 2 • trSum F K 3 α₂) = 0 := by
          simpa [trSum_apply, add_assoc] using hg
        have heq := (add_eq_zero_iff_eq_K F _ _).mp hadd
        simpa [Algebra.smul_def] using heq.symm
      have hv_zero : v = 0 := by
        apply hright_rad v hv_V
        intro u hu
        rw [htr_3_eq u hu v (hV_le_d hv_V)]
        exact (htr3_kerT_orth _ (trSum_mem_subF (by decide) h3n v)).mpr
          (by rw [htr3_v]; exact (mem_subF_one_iff _).mpr ⟨g 0, rfl⟩) u hu
      have hg0 : g 0 = 0 := by
        rw [hv_zero, map_zero] at htr3_v
        exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective F K)).mp htr3_v.symm
      -- Since `α₁, α₂` span a 2-dim space `V`, they are linearly independent!
      have hα_ind : LinearIndependent F ![α₁, α₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
        have hc0 : c 0 = 0 := by
          by_contra h0
          have hα₁_span : α₁ ∈ Submodule.span F ({α₂} : Set K) := by
            rw [Submodule.mem_span_singleton]
            refine ⟨(c 0)⁻¹ * c 1, ?_⟩
            have h1 : c 0 • α₁ = c 1 • α₂ := (add_eq_zero_iff_eq_K F _ _).mp hc
            rw [mul_smul, ← h1, ← mul_smul, inv_mul_cancel₀ h0, one_smul]
          have hV_le : V ≤ Submodule.span F ({α₂} : Set K) := by
            rw [Submodule.span_le]; intro z hz; rcases hz with rfl | rfl
            · exact hα₁_span
            · exact Submodule.subset_span rfl
          have hle1 : Module.finrank F V ≤ 1 := by
            have hspan1 : Module.finrank F (Submodule.span F ({α₂} : Set K)) ≤ 1 := by
              by_cases hα₂0 : α₂ = 0
              · rw [hα₂0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
              · exact le_of_eq (finrank_span_singleton hα₂0)
            exact le_trans (Submodule.finrank_mono hV_le) hspan1
          omega
        have hc1 : c 1 = 0 := by
          rw [hc0, zero_smul, zero_add] at hc
          by_contra h1
          have hα₂0 : α₂ = 0 := (smul_eq_zero.mp hc).resolve_left h1
          have hV_le : V ≤ Submodule.span F ({α₁} : Set K) := by
            rw [Submodule.span_le]; intro z hz; rcases hz with rfl | rfl
            · exact Submodule.subset_span rfl
            · rw [hα₂0]; exact Submodule.zero_mem _
          have hle1 : Module.finrank F V ≤ 1 := by
            have hspan1 : Module.finrank F (Submodule.span F ({α₁} : Set K)) ≤ 1 := by
              by_cases hα₁0 : α₁ = 0
              · rw [hα₁0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
              · exact le_of_eq (finrank_span_singleton hα₁0)
            exact le_trans (Submodule.finrank_mono hV_le) hspan1
          omega
        intro i; fin_cases i; exact hc0; exact hc1
      have hsum2 : (∑ i : Fin 2, (![g 1, g 2] i) • ![α₁, α₂] i) = 0 := by
        simpa [Fin.sum_univ_two, v] using hv_zero
      have h12 := Fintype.linearIndependent_iff.mp hα_ind _ hsum2
      intro i
      fin_cases i
      · exact hg0
      · exact h12 0
      · exact h12 1
    · rintro ⟨hα₁d, hα₂d, hind3⟩
      have hV_le_d : V ≤ subF F K d := by
        rw [Submodule.span_le]; intro x hx; rcases hx with rfl | rfl; exact hα₁d; exact hα₂d
      have hVd_eq : Vd = V := inf_eq_left.mpr hV_le_d
      have hdim_Vd : Module.finrank F Vd = 2 := by rw [hVd_eq, hdim_span]
      -- Show `pair` is surjective (or equivalently its transpose `Vd → Dual (ker T)` is injective)!
      let pairT : Vd →ₗ[F] Module.Dual F (kerT F K) :=
        { toFun := fun v =>
            { toFun := fun u => Algebra.trace F K (u.1 * v.1)
              map_add' := fun a b => by simp [add_mul, map_add]
              map_smul' := fun c a => by simp [map_smul] }
          map_add' := fun a b => by ext u; simp [mul_add, map_add]
          map_smul' := fun c a => by ext u; simp [map_smul] }
      have hpairT_inj : Function.Injective pairT := by
        rw [injective_iff_map_eq_zero]
        intro ⟨v, hv⟩ h0
        apply Subtype.ext
        have hall0 : ∀ u ∈ kerT F K, relTr F K 3 1 (u * trSum F K 3 v) = 0 := by
          intro u hu
          rw [← htr_3_eq u hu v hv.2, trSum_one_eq_algebraMap_trace]
          have h1 : pairT ⟨v, hv⟩ ⟨u, hu⟩ = 0 := by rw [h0]; rfl
          change Algebra.trace F K (u * v) = 0 at h1
          rw [h1, map_zero]
        have htr3_sub1 : trSum F K 3 v ∈ subF F K 1 :=
          (htr3_kerT_orth _ (trSum_mem_subF (by decide) h3n v)).mp hall0
        obtain ⟨c₀, hc₀⟩ := (mem_subF_one_iff _).mp htr3_sub1
        have hv_V : v ∈ V := hv.1
        rw [Submodule.mem_span_pair] at hv_V
        rcases hv_V with ⟨c₁, c₂, rfl⟩
        have hcomb : (∑ i : Fin 3, (![c₀, c₁, c₂] i) •
            ![(1 : K),
              ∑ i ∈ Finset.range (n / 3), α₁ ^ (q ^ (3 * i)),
              ∑ i ∈ Finset.range (n / 3), α₂ ^ (q ^ (3 * i))] i) = 0 := by
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          have h1 : c₁ • (∑ i ∈ Finset.range (n / 3), α₁ ^ (q ^ (3 * i))) +
              c₂ • (∑ i ∈ Finset.range (n / 3), α₂ ^ (q ^ (3 * i))) = trSum F K 3 (c₁ • α₁ + c₂ • α₂) := by
            simp only [map_add, map_smul, trSum_apply]; rfl
          rw [add_assoc, h1, ← hc₀, Algebra.smul_def, mul_one, add_self_K F]
        have hall_c := Fintype.linearIndependent_iff.mp hind3 _ hcomb
        have hc1 : c₁ = 0 := hall_c 1
        have hc2 : c₂ = 0 := hall_c 2
        simp [hc1, hc2]
      have hpairT_surj : Function.Surjective pairT :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
          rw [hdim_Vd, Subspace.dual_finrank_eq, finrank_kerT h3n])).mp hpairT_inj
      rw [injective_iff_map_eq_zero]
      intro u hu
      by_contra hu0
      -- Pick `f : Dual F (ker T)` with `f u = 1`, lift via `hpairT_surj` to `v ∈ Vd`, contradiction!
      obtain ⟨f, hfu⟩ := exists_dual_apply_eq_one (F := F) hu0
      obtain ⟨v, hv⟩ := hpairT_surj f
      have h0 : f u = 0 := by
        rw [← hv]
        change pair u v = 0
        rw [hu]; rfl
      rw [hfu] at h0; exact one_ne_zero h0
  · -- `¬ 3 ∣ k`: apply `trace_intersection_lemma` to `U = ker T ≤ subF 3`, `V = span {α₁, α₂}`!
    simp only [h3k, not_false_eq_true, true_and, false_and, or_false]
    have hgcd3d : Nat.gcd d 3 = 1 := by
      have h3p : Nat.Prime 3 := by decide
      have h3nd : ¬ 3 ∣ d := fun h => h3k (dvd_trans h (Nat.gcd_dvd_left k n))
      exact (h3p.coprime_iff_not_dvd.mpr h3nd).symm
    -- Show `u ↦ (u^e)⁻¹` permutes `ker T \ {0}` (just as in Theorem 7)!
    have hpow3_mod : ∀ z : K, z ∈ subF F K 3 → ∀ a b : ℕ, a % 3 = b % 3 → z ^ (q ^ a) = z ^ (q ^ b) := by
      intro z hz a b hab
      have hred : ∀ t : ℕ, z ^ (q ^ t) = z ^ (q ^ (t % 3)) := by
        intro t
        have hdiv : t = 3 * (t / 3) + t % 3 := (Nat.div_add_mod t 3).symm
        conv_lhs => rw [hdiv, pow_add, pow_mul, pow_q_mul_of_mem_subF hz]
      rw [hred a, hred b, hab]
    have hu_inv_e_kerT : ∀ u ∈ kerT F K, u ≠ 0 → (u ^ e)⁻¹ ∈ kerT F K := by
      intro u hu hu0
      have hu3 : u ∈ subF F K 3 := kerT_le_subF3 hu
      have hN_k : u ^ (q ^ (2 * k) + q ^ k + 1) = u ^ (q ^ 2 + q + 1) := by
        have hmod : k % 3 = 1 ∨ k % 3 = 2 := by omega
        simp only [pow_add, pow_one]
        rcases hmod with h1 | h2
        · rw [hpow3_mod u hu3 k 1 h1, hpow3_mod u hu3 (2 * k) 2 (by omega), pow_one]
        · rw [hpow3_mod u hu3 k 2 h2, hpow3_mod u hu3 (2 * k) 1 (by omega), pow_one]; ring
      have hN_sub1 : u ^ (q ^ 2 + q + 1) ∈ subF F K 1 := by
        rw [mem_subF, pow_one]
        have : (u ^ (q ^ 2 + q + 1)) ^ q = u ^ (q ^ 3) * u ^ (q ^ 2) * u ^ q := by
          simp only [pow_add, pow_one, mul_pow, ← pow_mul]
          rw [show q ^ 2 * q = q ^ 3 by ring, show q * q = q ^ 2 by ring]
        rw [this, hu3, pow_add, pow_add, pow_one]; ring
      have heq : (u ^ e)⁻¹ = (u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ (2 * k)) := by
        have hmul : u ^ (q ^ 2 + q + 1) = u ^ (q ^ (2 * k)) * u ^ e := by
          rw [← hN_k, pow_add, pow_add, pow_one]; simp only [e, pow_succ, mul_assoc]
        have hN0 : u ^ (q ^ 2 + q + 1) ≠ 0 := pow_ne_zero _ hu0
        have he0 : u ^ e ≠ 0 := pow_ne_zero _ hu0
        apply mul_left_cancel₀ hN0
        apply mul_right_cancel₀ he0
        calc u ^ (q ^ 2 + q + 1) * (u ^ e)⁻¹ * u ^ e = u ^ (q ^ 2 + q + 1) := by
              rw [mul_assoc, inv_mul_cancel₀ he0, mul_one]
          _ = u ^ (q ^ (2 * k)) * u ^ e := hmul
          _ = u ^ (q ^ 2 + q + 1) * ((u ^ (q ^ 2 + q + 1))⁻¹ * u ^ (q ^ (2 * k))) * u ^ e := by
              rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]
      rw [heq]
      obtain ⟨c, hc⟩ := (mem_subF_one_iff _).mp (subF_inv_mem hN_sub1)
      rw [← hc, ← Algebra.smul_def]
      apply Submodule.smul_mem (kerT F K) c
      rw [mem_kerT]
      have huT : u + u ^ q + u ^ (q ^ 2) = 0 := mem_kerT.mp hu
      have hpow := congrArg (· ^ (q ^ (2 * k))) huT
      rw [zero_pow (pow_ne_zero _ (card_F_pos (F := F)).ne'),
        pow_q_add (F := F), pow_q_add (F := F)] at hpow
      have hp1 : (u ^ q) ^ (q ^ (2 * k)) = (u ^ (q ^ (2 * k))) ^ q := by rw [← pow_mul, mul_comm, pow_mul]
      have hp2 : (u ^ (q ^ 2)) ^ (q ^ (2 * k)) = (u ^ (q ^ (2 * k))) ^ (q ^ 2) := by rw [← pow_mul, mul_comm, pow_mul]
      rwa [hp1, hp2] at hpow
    have hbij_kerT : ∀ u ∈ kerT F K, u ≠ 0 → ∃ w ∈ kerT F K, w ≠ 0 ∧ (w ^ e)⁻¹ = u := by
      have hodd3 : Odd (3 / Nat.gcd k 3) := by
        have hgcd : Nat.gcd k 3 = 1 := by
          have h3p : Nat.Prime 3 := by decide
          exact (h3p.coprime_iff_not_dvd.mpr h3k).symm
        rw [hgcd, Nat.div_one]; exact ⟨1, by norm_num⟩
      have hbij3 := pow_e_bijOn_subF (F := F) (K := K) hk0 (by decide : 0 < 3) hodd3
      let g : kerT F K → kerT F K := fun u =>
        ⟨(u.1 ^ e)⁻¹, by
          by_cases h0 : u.1 = 0
          · rw [h0, zero_pow (Nat.succ_ne_zero _), inv_zero]; exact Submodule.zero_mem _
          · exact hu_inv_e_kerT u.1 u.2 h0⟩
      have hginj : Function.Injective g := fun a b hab =>
        Subtype.ext (hbij3.2.1 (kerT_le_subF3 a.2) (kerT_le_subF3 b.2)
          (inv_injective (congrArg Subtype.val hab)))
      have hgsurj : Function.Surjective g := (Finite.injective_iff_surjective).mp hginj
      intro u hu hu0
      obtain ⟨⟨w, hw⟩, hgw⟩ := hgsurj ⟨u, hu⟩
      have hw_eq : (w ^ e)⁻¹ = u := congrArg Subtype.val hgw
      have hw0 : w ≠ 0 := fun h0 => hu0 (by rw [← hw_eq, h0, zero_pow (Nat.succ_ne_zero _), inv_zero])
      exact ⟨w, hw, hw0, hw_eq⟩
    have hcond_ti :
        (∀ u ∈ kerT F K, u ≠ 0 → ∃ δ ∈ subF F K d,
          δ * (u ^ e)⁻¹ ∈ Submodule.span F ({α₁, α₂} : Set K) ∧ trSum F K 1 δ ≠ 0) ↔
        (∀ u ∈ kerT F K, u ≠ 0 → ∃ δ ∈ subF F K d,
          δ * u ∈ Submodule.span F ({α₁, α₂} : Set K) ∧ relTr F K d 1 δ ≠ 0) := by
      constructor
      · intro h u hu hu0
        obtain ⟨w, hw, hw0, rfl⟩ := hbij_kerT u hu hu0
        obtain ⟨δ, hδd, hδsp, htr⟩ := h w hw hw0
        rw [trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hδd] at htr
        exact ⟨δ, hδd, hδsp, htr⟩
      · intro h u hu hu0
        obtain ⟨δ, hδd, hδsp, htr⟩ := h (u ^ e)⁻¹ (hu_inv_e_kerT u hu hu0) (inv_ne_zero (pow_ne_zero e hu0))
        rw [← trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hδd] at htr
        exact ⟨δ, hδd, hδsp, htr⟩
    rw [hcond_ti]
    have hti := trace_intersection_lemma (F := F) (K := K) hd0 (by decide : 0 < 3) hdn h3n
      (kerT F K) (Submodule.span F ({α₁, α₂} : Set K)) kerT_le_subF3
      (fun a ha u hu => by
        rw [hgcd3d] at ha
        obtain ⟨c, rfl⟩ := (mem_subF_one_iff a).mp ha
        rw [← Algebra.smul_def]; exact Submodule.smul_mem _ c hu)
      (by rw [hgcd3d, finrank_kerT h3n]; decide)
      (by rw [finrank_kerT h3n, hdim_span])
    rw [hti]
    constructor
    · rintro ⟨lam, hlam_d, hlam_tr, hV_eq⟩
      rw [hgcd3d] at hlam_tr
      rw [← trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hlam_d,
        trSum_one_apply] at hlam_tr
      refine ⟨lam, hlam_d, hlam_tr, ?_⟩
      rw [hV_eq]; ext v
      simp only [SetLike.mem_coe, Submodule.mem_map, LinearMap.mulLeft_apply, mem_kerT,
        Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩
    · rintro ⟨lam, hlam_d, hlam_tr, hset_eq⟩
      refine ⟨lam, hlam_d, ?_, ?_⟩
      · rw [hgcd3d, ← trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hlam_d,
          trSum_one_apply]
        exact hlam_tr
      · apply SetLike.coe_injective
        rw [hset_eq]; ext v
        simp only [SetLike.mem_coe, Submodule.mem_map, LinearMap.mulLeft_apply, mem_kerT,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

/-! ### Theorem 9 (`subfield_kernel` in arXiv:2612.46533) -/

lemma perm_subfield_kernel_iff_proof
    (k r : ℕ) (hk0 : 0 < k) (hkn : k < Module.finrank F K)
    (hr0 : 0 < r) (hrn : r ∣ Module.finrank F K)
    (A L : K →ₗ[F] K)
    (hA : ∀ x : K, A x = x + x ^ (Fintype.card F ^ r))
    (hLrank : Module.finrank F (LinearMap.range L) = r) :
    Function.Bijective (fun x : K => A x + L (x ^ (Fintype.card F ^ k + 1))) ↔
      Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K)) ∧
      ((¬ r ∣ k ∧
        ∃ lam : K,
          lam ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = lam ∧
          (∑ i ∈ Finset.range (Module.finrank F K / Nat.gcd k r),
            lam ^ (Fintype.card F ^ (Nat.gcd k r * i))) = 1 ∧
          ∃ ell : K →ₗ[F] K,
            (∀ x : K, L x = ell (∑ i ∈ Finset.range (Module.finrank F K / r),
              (lam * x) ^ (Fintype.card F ^ (r * i)))) ∧
            (∀ x : K, x ^ (Fintype.card F ^ r) = x →
              (∑ i ∈ Finset.range (Module.finrank F K / r),
                (ell x) ^ (Fintype.card F ^ (r * i))) = 0 → x = 0)) ∨
       (r ∣ k ∧
        ∃ ell : K →ₗ[F] K,
          (∀ x : K, L x = ell (∑ i ∈ Finset.range
            (Module.finrank F K / Nat.gcd k (Module.finrank F K)),
            x ^ (Fintype.card F ^ (Nat.gcd k (Module.finrank F K) * i)))) ∧
          (∀ x : K, x ^ (Fintype.card F ^ r) = x →
            (∑ i ∈ Finset.range (Module.finrank F K / r),
              (ell x) ^ (Fintype.card F ^ (r * i))) = 0 → x = 0))) := by
  classical
  set q := Fintype.card F
  set n := Module.finrank F K
  set d := Nat.gcd k n
  set s := Nat.gcd k r
  set e := q ^ k + 1
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left n hk0
  have hdn : d ∣ n := Nat.gcd_dvd_right k n
  have hs_eq : s = Nat.gcd d r := by
    have h1 : Nat.gcd k (Nat.gcd n r) = Nat.gcd (Nat.gcd k n) r := (Nat.gcd_assoc k n r).symm
    rwa [Nat.gcd_eq_right hrn] at h1
  have hs0 : 0 < s := Nat.gcd_pos_of_pos_left r hk0
  have hsd : s ∣ d := by rw [hs_eq]; exact Nat.gcd_dvd_left d r
  have hsr : s ∣ r := Nat.gcd_dvd_right k r
  have hsn : s ∣ n := dvd_trans hsr hrn
  have hA_eq : A = artinMap F K r := by ext x; exact hA x
  have hkerA : LinearMap.ker A = subF F K r := by
    rw [hA_eq, ker_artinMap, Nat.gcd_eq_left hrn]
  have himA : LinearMap.range A = LinearMap.ker (trSum F K r) := by
    rw [hA_eq, range_artinMap hr0, Nat.gcd_eq_left hrn]
  have hnullA : Module.finrank F (LinearMap.ker A) = r := by
    rw [hkerA, finrank_subF_of_dvd hr0 hrn]
  have hdim_orthL : Module.finrank F (orth F K (LinearMap.ker L)) = r := by
    have h1 := finrank_orth (F := F) (K := K) (LinearMap.ker L)
    have h2 := LinearMap.finrank_range_add_finrank_ker L
    omega
  -- Reduce via `perm_minimal_rank_iff`.
  have hstep1 : Function.Bijective (fun x : K => A x + L (x ^ e)) ↔
      Odd (n / d) ∧ IsCompl (LinearMap.ker (trSum F K r)) (LinearMap.range L) ∧
      ∀ u ∈ subF F K r, u ≠ 0 →
        ∃ δ ∈ subF F K d, δ * (u ^ e)⁻¹ ∈ orth F K (LinearMap.ker L) ∧ trSum F K 1 δ ≠ 0 := by
    rw [perm_minimal_rank_iff k hk0 hkn A L (by omega), himA]
    constructor
    · rintro ⟨hcompl, hall⟩
      have hodd : Odd (n / d) := by
        by_contra hnot
        have hev : Even (n / d) := Nat.not_odd_iff_even.mp hnot
        exact not_perm_of_even_quot_and_singular_proof k hk0 hkn A L hev (by omega)
          ((perm_minimal_rank_iff k hk0 hkn A L (by omega)).mpr ⟨by rwa [himA], hall⟩)
      refine ⟨hodd, hcompl, fun u hu hu0 => hall u hu0 (by rw [← LinearMap.mem_ker, hkerA]; exact hu)⟩
    · rintro ⟨_, hcompl, hall⟩
      refine ⟨hcompl, fun u hu0 hAu => hall u (by rw [← hkerA, LinearMap.mem_ker]; exact hAu) hu0⟩
  rw [hstep1]
  refine and_congr_right fun hodd => ?_
  -- Since `(r / s) ∣ (n / d)`, `Odd (r / s)`, so `u ↦ (u^e)⁻¹` permutes `subF F K r \ {0}`!
  have hrs_dvd : (r / s) ∣ (n / d) := by
    have h1 : (r / s) * d = (d / s) * r := by
      have hsd' := Nat.mul_div_cancel' hsd
      have hsr' := Nat.mul_div_cancel' hsr
      have : s * ((r / s) * d) = s * ((d / s) * r) := by
        calc s * ((r / s) * d) = (s * (r / s)) * d := by ring
          _ = r * d := by rw [hsr']
          _ = (s * (d / s)) * r := by rw [hsd']; ring
          _ = s * ((d / s) * r) := by ring
      exact Nat.eq_of_mul_eq_mul_left hs0 this
    -- Since `gcd(r/s, d/s) = 1` and `(r/s) ∣ (d/s) * (n/d)` (wait: `r * (n/r) = n = d * (n/d)`):
    -- `(r/s) * (n/r) = (d/s) * (n/d)`!
    have h2 : (r / s) * (n / r) = (d / s) * (n / d) := by
      have hrn' := Nat.mul_div_cancel' hrn
      have hdn' := Nat.mul_div_cancel' hdn
      have hsd' := Nat.mul_div_cancel' hsd
      have hsr' := Nat.mul_div_cancel' hsr
      have : s * ((r / s) * (n / r)) = s * ((d / s) * (n / d)) := by
        calc s * ((r / s) * (n / r)) = (s * (r / s)) * (n / r) := by ring
          _ = r * (n / r) := by rw [hsr']
          _ = n := hrn'
          _ = d * (n / d) := hdn'.symm
          _ = (s * (d / s)) * (n / d) := by rw [hsd']
          _ = s * ((d / s) * (n / d)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hs0 this
    have hcop_rs : Nat.Coprime (r / s) (d / s) := by
      rw [hs_eq]; exact (Nat.coprime_div_gcd_div_gcd (by rw [← hs_eq]; exact hs0)).symm
    exact hcop_rs.dvd_of_dvd_mul_left ⟨n / r, h2.symm⟩
  have hodd_rs : Odd (r / s) := Odd.of_dvd_nat hodd hrs_dvd
  have hbij_r := pow_e_bijOn_subF (F := F) (K := K) hk0 hr0 hodd_rs
  have hinv_e_bij : ∀ u ∈ subF F K r, u ≠ 0 → ∃ w ∈ subF F K r, w ≠ 0 ∧ (w ^ e)⁻¹ = u := by
    intro u hu hu0
    obtain ⟨w, hw, hwe⟩ := hbij_r.2.2 (subF_inv_mem hu)
    dsimp only at hwe
    have hw0 : w ≠ 0 := fun h0 => inv_ne_zero hu0 (by rw [← hwe, h0, zero_pow (Nat.succ_ne_zero _)])
    exact ⟨w, hw, hw0, by rw [show w ^ e = u⁻¹ from hwe, inv_inv]⟩
  have hcond_u :
      (∀ u ∈ subF F K r, u ≠ 0 → ∃ δ ∈ subF F K d, δ * (u ^ e)⁻¹ ∈ orth F K (LinearMap.ker L) ∧ trSum F K 1 δ ≠ 0) ↔
      (∀ u ∈ subF F K r, u ≠ 0 → ∃ δ ∈ subF F K d, δ * u ∈ orth F K (LinearMap.ker L) ∧ relTr F K d 1 δ ≠ 0) := by
    constructor
    · intro h u hu hu0
      obtain ⟨w, hw, hw0, rfl⟩ := hinv_e_bij u hu hu0
      obtain ⟨δ, hδd, hδo, htr⟩ := h w hw hw0
      rw [trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hδd] at htr
      exact ⟨δ, hδd, hδo, htr⟩
    · intro h u hu hu0
      have hue : (u ^ e)⁻¹ ∈ subF F K r := subF_inv_mem (subF_pow_mem hu e)
      obtain ⟨δ, hδd, hδo, htr⟩ := h (u ^ e)⁻¹ hue (inv_ne_zero (pow_ne_zero e hu0))
      rw [← trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hδd] at htr
      exact ⟨δ, hδd, hδo, htr⟩
  rw [hcond_u]
  by_cases hrk : r ∣ k
  · simp only [hrk, not_true_eq_false, false_and, true_and, false_or]
    have hrd : r ∣ d := Nat.dvd_gcd hrk hrn
    -- `r ∣ k`: `subF r ≤ subF d`.
    constructor
    · rintro ⟨hcompl, hall⟩
      -- Show `orth (ker L) ≤ subF d` and `subF r ⊓ ker L = ⊥`!
      set V := orth F K (LinearMap.ker L)
      set Vd := V ⊓ subF F K d
      let pair : subF F K r →ₗ[F] Module.Dual F Vd :=
        { toFun := fun u =>
            { toFun := fun v => Algebra.trace F K (u.1 * v.1)
              map_add' := fun a b => by simp [mul_add, map_add]
              map_smul' := fun c a => by simp [map_smul] }
          map_add' := fun a b => by ext v; simp [add_mul, map_add]
          map_smul' := fun c a => by ext v; simp [map_smul] }
      have hpair_inj : Function.Injective pair := by
        rw [injective_iff_map_eq_zero]
        intro ⟨u, hu⟩ hpu
        apply Subtype.ext
        by_contra hu0
        obtain ⟨δ, hδd, hδV, htr⟩ := hall u hu hu0
        rw [← trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hδd] at htr
        apply htr
        have hv_Vd : δ * u ∈ Vd := ⟨hδV, subF_mul_mem hδd (subF_le_of_dvd hrd hu)⟩
        -- Wait: `δ * u ∈ Vd`, we want `v = δ * u⁻¹`! Apply `hall` to `u⁻¹ ∈ subF r`!
        obtain ⟨δ', hδ'd, hδ'V, htr'⟩ := hall u⁻¹ (subF_inv_mem hu) (inv_ne_zero hu0)
        rw [← trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd hδ'd] at htr'
        have hv' : δ' * u⁻¹ ∈ Vd := ⟨hδ'V, subF_mul_mem hδ'd (subF_inv_mem (subF_le_of_dvd hrd hu))⟩
        have h0 : pair ⟨u, hu⟩ ⟨δ' * u⁻¹, hv'⟩ = 0 := by rw [hpu]; rfl
        change Algebra.trace F K (u * (δ' * u⁻¹)) = 0 at h0
        have htr0 : trSum F K 1 δ' = 0 := by
          rw [trSum_one_eq_algebraMap_trace,
            show δ' = u * (δ' * u⁻¹) by rw [mul_comm, inv_mul_cancel_right₀ hu0], h0, map_zero]
        exact (htr' htr0).elim
      have hdim_Vd_ge : r ≤ Module.finrank F Vd := by
        have h1 := LinearMap.finrank_le_finrank_of_injective hpair_inj
        rwa [finrank_subF_of_dvd hr0 hrn, Subspace.dual_finrank_eq] at h1
      have hV_le_d : V ≤ subF F K d := by
        have hle : Module.finrank F Vd ≤ Module.finrank F V := Submodule.finrank_mono inf_le_left
        have heq : Vd = V := Submodule.eq_of_le_of_finrank_eq inf_le_left (by omega)
        rw [← heq]; exact inf_le_right
      have hker_le : LinearMap.ker (trSum F K d) ≤ LinearMap.ker L := by
        rw [← orth_subF hd0 hdn, ← orth_orth (LinearMap.ker L)]
        exact orth_antitone hV_le_d
      obtain ⟨ell, hL_comp⟩ := (kernel_factor_lemma (trSum F K d) L).mp hker_le
      -- Check `∀ x ∈ subF r, trSum r (ell x) = 0 → x = 0`:
      -- On `subF r ≤ subF d`, `trSum d x = x` (since `Odd (n/d)`!), so `ell x = L x`!
      -- Wait: `ker L ⊓ subF r = ⊥` because `pair` is bijective (`dim subF r = dim Vd = r`)!
      have hkerL_inf_r : LinearMap.ker L ⊓ subF F K r = ⊥ := by
        have hpair_surj : Function.Surjective pair :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
            have hle : Module.finrank F Vd ≤ Module.finrank F V := Submodule.finrank_mono inf_le_left
            rw [finrank_subF_of_dvd hr0 hrn, Subspace.dual_finrank_eq]; omega)).mp hpair_inj
        rw [eq_bot_iff]; intro u ⟨huL, hur⟩
        by_contra hu0
        have hu_orth : ∀ v ∈ Vd, Algebra.trace F K (u * v) = 0 := by
          intro v hv
          apply FaithfulSMul.algebraMap_injective F K
          rw [map_zero, ← trSum_one_eq_algebraMap_trace]
          exact hv.1 u huL
        have hpu : pair ⟨u, hur⟩ = 0 := by ext ⟨v, hv⟩; exact hu_orth v hv
        exact hu0 (congrArg Subtype.val (hpair_inj (hpu.trans (map_zero pair).symm)))
      refine ⟨ell, fun x => by rw [hL_comp]; rfl, fun x hxr htr0 => ?_⟩
      have hLx : L x = ell x := by
        rw [hL_comp, LinearMap.comp_apply, trSum_of_mem_subF (subF_le_of_dvd hrd hxr)]
        have hne : ¬ Even (n / d) := Nat.not_even_iff_odd.mpr hodd
        rw [ite_eq_right_iff.mpr (fun h => (hne h).elim)]
      have hLx_mem : L x ∈ LinearMap.ker (trSum F K r) ⊓ LinearMap.range L :=
        ⟨by change trSum F K r (L x) = 0; rw [hLx]; exact htr0, ⟨x, rfl⟩⟩
      rw [disjoint_iff.mp hcompl.1] at hLx_mem
      have hx_mem : x ∈ LinearMap.ker L ⊓ subF F K r := ⟨hLx_mem, hxr⟩
      rw [hkerL_inf_r] at hx_mem
      exact hx_mem
    · rintro ⟨ell, hL_eq, hinj_ell⟩
      -- Show `L x = ell x` for `x ∈ subF r`, so `ell` maps `subF r` injectively into `range L` of dim `r`,
      -- hence `range L = (subF r).map ell` and `IsCompl (ker (trSum r)) (range L)`, and `orth (ker L) ≤ subF d`!
      have hLx_subr : ∀ x ∈ subF F K r, L x = ell x := by
        intro x hx
        rw [hL_eq x]
        have htr : (∑ i ∈ Finset.range (n / d), x ^ (q ^ (d * i))) = x := by
          rw [← trSum_apply, trSum_of_mem_subF (subF_le_of_dvd hrd hx)]
          exact ite_eq_right_iff.mpr (fun h => ((Nat.not_even_iff_odd.mpr hodd) h).elim)
        rw [htr]
      have hker_le : LinearMap.ker (trSum F K d) ≤ LinearMap.ker L := by
        intro x hx; rw [LinearMap.mem_ker, hL_eq x, show (∑ i ∈ Finset.range (n / d), x ^ (q ^ (d * i))) = 0 from hx,
          map_zero]
      have horth_le_d : orth F K (LinearMap.ker L) ≤ subF F K d := by
        rw [← orth_ker_trSum hd0 hdn]; exact orth_antitone hker_le
      have hL_inj_r : ∀ x ∈ subF F K r, L x = 0 → x = 0 := by
        intro x hx hLx0
        apply hinj_ell x hx
        rw [← hLx_subr x hx, hLx0]
        change trSum F K r 0 = 0; exact map_zero _
      have himL_eq : (subF F K r).map L = LinearMap.range L := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩
        · have h1 : Module.finrank F ((subF F K r).map L) = Module.finrank F (subF F K r) := by
            let f : subF F K r →ₗ[F] (subF F K r).map L :=
              { toFun := fun x => ⟨L x.1, ⟨x.1, x.2, rfl⟩⟩
                map_add' := fun a b => Subtype.ext (map_add L a.1 b.1)
                map_smul' := fun c a => Subtype.ext (map_smul L c a.1) }
            have hinj : Function.Injective f := by
              rw [injective_iff_map_eq_zero]; intro x hx
              exact Subtype.ext (hL_inj_r x.1 x.2 (congrArg Subtype.val hx))
            have hsurj : Function.Surjective f := by rintro ⟨_, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
            exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq.symm
          rw [h1, finrank_subF_of_dvd hr0 hrn, hLrank]
      have hdisj : LinearMap.ker (trSum F K r) ⊓ LinearMap.range L = ⊥ := by
        rw [eq_bot_iff, ← himL_eq]; rintro _ ⟨htr, ⟨x, hxr, rfl⟩⟩
        have hx0 : x = 0 := hinj_ell x hxr (by rw [← hLx_subr x hxr]; exact htr)
        rw [hx0, map_zero]; rfl
      have hcompl : IsCompl (LinearMap.ker (trSum F K r)) (LinearMap.range L) := by
        refine ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr ?_⟩
        apply Submodule.eq_top_of_finrank_eq
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (trSum F K r)) (LinearMap.range L)
        have h2 := finrank_ker_trSum (F := F) (K := K) hr0 hrn
        rw [hdisj, finrank_bot, add_zero, hLrank] at h1
        omega
      refine ⟨hcompl, ?_⟩
      -- Show `∀ u ∈ subF r \ {0}, ∃ δ ∈ subF d, δ * u ∈ orth (ker L) ∧ relTr d 1 δ ≠ 0`.
      -- Since `subF r ⊓ ker L = ⊥`, `pair : subF r → Dual (orth (ker L))` is injective!
      -- Wait: `ker L ⊓ subF r = ⊥` means for `u ∈ subF r \ {0}`, `u ∉ ker L = orth (orth (ker L))`,
      -- so `∃ v ∈ orth (ker L), trSum 1 (u * v) ≠ 0`! Since `v ∈ orth (ker L) ≤ subF d`, take `δ = v * u⁻¹`!
      intro u hu hu0
      have hu_nker : u⁻¹ ∉ LinearMap.ker L := fun h =>
        inv_ne_zero hu0 (hL_inj_r u⁻¹ (subF_inv_mem hu) h)
      rw [← orth_orth (LinearMap.ker L)] at hu_nker
      obtain ⟨v, hv_orth, htr⟩ := exists_orth_trace_ne_zero (F := F) hu_nker
      rw [orth_orth] at hv_orth
      have hv_d : v ∈ subF F K d := horth_le_d hv_orth
      refine ⟨u⁻¹ * v, subF_mul_mem (subF_le_of_dvd hrd (subF_inv_mem hu)) hv_d, ?_, ?_⟩
      · rwa [mul_comm u⁻¹, mul_assoc, inv_mul_cancel₀ hu0, mul_one]
      · rwa [← trSum_eq_relTr_of_mem_subF_of_odd (by decide) (one_dvd d) hdn hodd
          (subF_mul_mem (subF_le_of_dvd hrd (subF_inv_mem hu)) hv_d)]
  · -- `¬ r ∣ k`: apply `trace_intersection_lemma` to `U = subF r`, `V = orth (ker L)`!
    simp only [hrk, not_false_eq_true, true_and, false_and, or_false]
    have hs_lt_r : s < r := by
      have hle : s ≤ r := Nat.le_of_dvd hr0 hsr
      have hne : s ≠ r := fun h => hrk (h ▸ Nat.gcd_dvd_left k r)
      omega
    have hti := trace_intersection_lemma (F := F) (K := K) hd0 hr0 hdn hrn
      (subF F K r) (orth F K (LinearMap.ker L)) (le_refl _)
      (fun a ha u hu => subF_mul_mem (subF_le_of_dvd (Nat.gcd_dvd_right d r) ha) hu)
      (by rw [← hs_eq, finrank_subF_of_dvd hr0 hrn]; exact hs_lt_r)
      (by rw [finrank_subF_of_dvd hr0 hrn, hdim_orthL])
    rw [hti]
    constructor
    · rintro ⟨hcompl, ⟨lam, hlam_d, hlam_tr, horth_eq⟩⟩
      have hlam0 : lam ≠ 0 := by intro h0; rw [h0, map_zero] at hlam_tr; exact zero_ne_one hlam_tr
      rw [← hs_eq] at hlam_tr
      -- `ker L = orth (lam * subF r) = lam⁻¹ * ker (trSum r) = ker (x ↦ trSum r (lam * x))`!
      let φ : K →ₗ[F] K := (trSum F K r).comp (LinearMap.mulLeft F lam)
      have hker_eq : LinearMap.ker φ = LinearMap.ker L := by
        have hker_φ : LinearMap.ker φ = (LinearMap.ker (trSum F K r)).map (LinearMap.mulLeft F lam⁻¹) := by
          ext x
          simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearMap.mulLeft_apply,
            Submodule.mem_map]
          constructor
          · intro hx; exact ⟨lam * x, hx, inv_mul_cancel_left₀ hlam0 x⟩
          · rintro ⟨y, hy, rfl⟩; rwa [mul_inv_cancel_left₀ hlam0]
        rw [hker_φ, ← orth_subF hr0 hrn, ← orth_mul_left hlam0, ← horth_eq, orth_orth]
      obtain ⟨ell, hL_comp⟩ := (kernel_factor_lemma φ L).mp (le_of_eq hker_eq)
      refine ⟨lam, hlam_d, ?_, ell, fun x => by rw [hL_comp]; rfl, fun x hxr htr0 => ?_⟩
      · rw [← trSum_eq_relTr_of_mem_subF_of_odd hs0 hsd hdn hodd hlam_d] at hlam_tr
        exact hlam_tr
      · -- `φ` is surjective onto `subF r`, so `ell x ∈ range L`!
        have hx_im : x ∈ LinearMap.range φ := by
          have : x ∈ LinearMap.range (trSum F K r) := by rw [range_trSum hr0 hrn]; exact hxr
          rcases this with ⟨y, hy⟩
          exact ⟨lam⁻¹ * y, by simp [φ, mul_inv_cancel_left₀ hlam0, hy]⟩
        rcases hx_im with ⟨y, hy⟩
        have hLy : L y = ell x := by rw [hL_comp, LinearMap.comp_apply, hy]
        have hmem : L y ∈ LinearMap.ker (trSum F K r) ⊓ LinearMap.range L :=
          ⟨by change trSum F K r (L y) = 0; rw [hLy]; exact htr0, ⟨y, rfl⟩⟩
        rw [disjoint_iff.mp hcompl.1] at hmem
        have hy_ker : y ∈ LinearMap.ker φ := hker_eq.symm ▸ hmem
        exact hy.symm.trans hy_ker
    · rintro ⟨lam, hlam_d, hlam_tr, ell, hL_eq, hinj_ell⟩
      have hlam_tr' : relTr F K d s lam = 1 := by
        rw [← trSum_eq_relTr_of_mem_subF_of_odd hs0 hsd hdn hodd hlam_d]
        exact hlam_tr
      have hlam0 : lam ≠ 0 := by intro h0; rw [h0, map_zero] at hlam_tr'; exact zero_ne_one hlam_tr'
      let φ : K →ₗ[F] K := (trSum F K r).comp (LinearMap.mulLeft F lam)
      have hL_comp : L = ell.comp φ := by ext x; exact hL_eq x
      have hker_φ_le : LinearMap.ker φ ≤ LinearMap.ker L := by
        rw [hL_comp]; intro x hx; simp [LinearMap.mem_ker.mp hx]
      have hrange_φ : LinearMap.range φ = subF F K r := by
        ext x
        simp only [LinearMap.mem_range, φ, LinearMap.comp_apply, LinearMap.mulLeft_apply]
        constructor
        · rintro ⟨y, rfl⟩; exact trSum_mem_subF hr0 hrn _
        · intro hx
          have : x ∈ LinearMap.range (trSum F K r) := by rw [range_trSum hr0 hrn]; exact hx
          rcases this with ⟨y, hy⟩
          exact ⟨lam⁻¹ * y, by rw [mul_inv_cancel_left₀ hlam0, hy]⟩
      have hdim_ker_φ : Module.finrank F (LinearMap.ker φ) = n - r := by
        have h1 := LinearMap.finrank_range_add_finrank_ker φ
        rw [hrange_φ, finrank_subF_of_dvd hr0 hrn] at h1; omega
      have hdim_ker_L : Module.finrank F (LinearMap.ker L) = n - r := by
        have h1 := LinearMap.finrank_range_add_finrank_ker L
        rw [hLrank] at h1; omega
      have hker_eq : LinearMap.ker L = LinearMap.ker φ :=
        (Submodule.eq_of_le_of_finrank_eq hker_φ_le (by omega)).symm
      have horth_eq : orth F K (LinearMap.ker L) = (subF F K r).map (LinearMap.mulLeft F lam) := by
        have hker_φ : LinearMap.ker φ = (LinearMap.ker (trSum F K r)).map (LinearMap.mulLeft F lam⁻¹) := by
          ext x
          simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearMap.mulLeft_apply,
            Submodule.mem_map]
          constructor
          · intro hx; exact ⟨lam * x, hx, inv_mul_cancel_left₀ hlam0 x⟩
          · rintro ⟨y, hy, rfl⟩; rwa [mul_inv_cancel_left₀ hlam0]
        rw [hker_eq, hker_φ, orth_mul_left (inv_ne_zero hlam0), inv_inv, orth_ker_trSum hr0 hrn]
      have hdisj : LinearMap.ker (trSum F K r) ⊓ LinearMap.range L = ⊥ := by
        rw [eq_bot_iff]; rintro _ ⟨htr, ⟨y, rfl⟩⟩
        have hφy : φ y ∈ subF F K r := by rw [← hrange_φ]; exact ⟨y, rfl⟩
        have hφ0 : φ y = 0 := hinj_ell (φ y) hφy (by rw [← LinearMap.comp_apply, ← hL_comp]; exact htr)
        rw [hL_comp, LinearMap.comp_apply, hφ0, map_zero]; rfl
      have hcompl : IsCompl (LinearMap.ker (trSum F K r)) (LinearMap.range L) := by
        refine ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr ?_⟩
        apply Submodule.eq_top_of_finrank_eq
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (trSum F K r)) (LinearMap.range L)
        have h2 := finrank_ker_trSum (F := F) (K := K) hr0 hrn
        rw [hdisj, finrank_bot, add_zero, hLrank] at h1
        omega
      refine ⟨hcompl, lam, hlam_d, ?_, horth_eq⟩
      rwa [← hs_eq]

/-! ### Theorem 10 (`trace_constructions` in arXiv:2612.46533) -/

lemma perm_trace_construction_iff_proof
    (k r : ℕ) (hk0 : 0 < k) (_hkn : k < Module.finrank F K)
    (hodd : Odd (Module.finrank F K / Nat.gcd k (Module.finrank F K)))
    (hdr : Nat.gcd k (Module.finrank F K) ∣ r) (hrn : r ∣ Module.finrank F K)
    (α β : K) (hα0 : α ≠ 0)
    (hαd : α ^ (Fintype.card F ^ Nat.gcd k (Module.finrank F K)) = α) :
    Function.Bijective (fun x : K =>
      let q := Fintype.card F
      let n := Module.finrank F K
      let d := Nat.gcd k n
      x + x ^ (q ^ k) +
      α * (∑ i ∈ Finset.range (n / r), (x ^ (q ^ k + 1)) ^ (q ^ (r * i))) +
      (α + β) * (∑ i ∈ Finset.range (n / d), (x ^ (q ^ k + 1)) ^ (q ^ (d * i)))) ↔
      (∑ i ∈ Finset.range (Module.finrank F K / Nat.gcd k (Module.finrank F K)),
        β ^ (Fintype.card F ^ (Nat.gcd k (Module.finrank F K) * i))) ≠ 0 := by
  set q := Fintype.card F
  set n := Module.finrank F K
  set d := Nat.gcd k n
  set e := q ^ k + 1
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left n hk0
  have hdn : d ∣ n := Nat.gcd_dvd_right k n
  have hr0 : 0 < r := by
    by_contra h0; push Not at h0
    have : r = 0 := Nat.le_zero.mp h0
    rw [this] at hrn
    have hn0 : 0 < n := finrank_pos_FK (F := F) (K := K)
    rcases hrn with ⟨t, ht⟩; simp at ht; omega
  -- `n / r` and `r / d` are both odd because `(n / r) * (r / d) = n / d` is odd!
  have hprod_div : (r / d) * (n / r) = n / d := by
    have h1 : d * ((r / d) * (n / r)) = d * (n / d) := by
      calc d * ((r / d) * (n / r)) = (d * (r / d)) * (n / r) := by ring
        _ = r * (n / r) := by rw [Nat.mul_div_cancel' hdr]
        _ = n := Nat.mul_div_cancel' hrn
        _ = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
    exact Nat.eq_of_mul_eq_mul_left hd0 h1
  have hodd_nr : Odd (n / r) := Odd.of_dvd_nat hodd ⟨r / d, by rw [mul_comm, hprod_div]⟩
  have hodd_rd : Odd (r / d) := Odd.of_dvd_nat hodd ⟨n / r, hprod_div.symm⟩
  set f : K → K := fun x =>
    x + x ^ (q ^ k) + α * trSum F K r (x ^ e) + (α + β) * trSum F K d (x ^ e)
  have htrd_f : ∀ x : K, trSum F K d (f x) = trSum F K d β * trSum F K d (x ^ e) := by
    intro x
    have hart : trSum F K d (x + x ^ (q ^ k)) = 0 := by
      have : x + x ^ (q ^ k) ∈ LinearMap.range (artinMap F K k) := ⟨x, rfl⟩
      rw [range_artinMap hk0] at this; exact this
    have htr_r : trSum F K d (α * trSum F K r (x ^ e)) = α * trSum F K d (x ^ e) := by
      rw [trSum_mul_left_of_mem_subF (m := d) hαd,
        trSum_eq_relTr_of_mem_subF_of_odd hd0 hdr hrn hodd_nr (trSum_mem_subF hr0 hrn _),
        relTr_trSum hd0 hdr hrn]
    have htr_d : trSum F K d ((α + β) * trSum F K d (x ^ e)) =
        (α + trSum F K d β) * trSum F K d (x ^ e) := by
      rw [mul_comm, trSum_mul_left_of_mem_subF (m := d) (trSum_mem_subF hd0 hdn _),
        map_add, trSum_of_mem_subF hαd,
        ite_eq_right_iff.mpr (fun h => ((Nat.not_even_iff_odd.mpr hodd) h).elim), mul_comm]
    simp only [f, map_add, hart, zero_add, htr_r, htr_d]
    calc α * trSum F K d (x ^ e) + (α + trSum F K d β) * trSum F K d (x ^ e)
        = (α + α) * trSum F K d (x ^ e) + trSum F K d β * trSum F K d (x ^ e) := by ring
      _ = trSum F K d β * trSum F K d (x ^ e) := by rw [add_self_K F, zero_mul, zero_add]
  constructor
  · intro hbij htrβ0
    change trSum F K d β = 0 at htrβ0
    -- Every `f x` lies in `ker (trSum d)`, contradicting surjectivity of `f` onto `K` (since `trSum d ≠ 0`)!
    have h1_mem : (1 : K) ∈ LinearMap.range (trSum F K d) := by
      rw [range_trSum hd0 hdn]; exact subF_one_mem d
    rcases h1_mem with ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hbij.2 y
    have h0 : trSum F K d (f x) = 0 := by rw [htrd_f x, htrβ0, zero_mul]
    rw [show f x = y from hx, hy] at h0
    exact one_ne_zero h0
  · intro htrβ_ne
    change trSum F K d β ≠ 0 at htrβ_ne
    -- Define `g(x) = x + x^(q^k) + α * trSum r (x^e)` and show `g` is bijective, and `f x = g x + c * trSum d (f x)`!
    set g : K → K := fun x => x + x ^ (q ^ k) + α * trSum F K r (x ^ e)
    have hf_to_g : ∀ x : K, g x = f x + (α + β) * (trSum F K d β)⁻¹ * trSum F K d (f x) := by
      intro x
      have htr_xe : trSum F K d (x ^ e) = (trSum F K d β)⁻¹ * trSum F K d (f x) := by
        rw [htrd_f x, inv_mul_cancel_left₀ htrβ_ne]
      have hfg : f x = g x + (α + β) * trSum F K d (x ^ e) := rfl
      conv_rhs => arg 1; rw [hfg]
      rw [htr_xe, add_assoc]
      have h0 : (α + β) * ((trSum F K d β)⁻¹ * trSum F K d (f x)) +
          (α + β) * (trSum F K d β)⁻¹ * trSum F K d (f x) = 0 := by
        rw [← mul_assoc]; exact add_self_K F _
      rw [h0, add_zero]
    -- Prove `g` is bijective via splitting `K = ker (trSum r) ⊕ subF r`!
    have hg_bij : Function.Bijective g := by
      refine (Finite.injective_iff_bijective).mp ?_
      intro x₁ x₂ hgx
      -- Decompose `x = u + v` with `u ∈ ker (trSum r)`, `v ∈ subF r`:
      -- specifically `v = trSum r x`, `u = x + trSum r x` (since `Odd (n/r)` ⇒ `trSum r (trSum r x) = trSum r x`)!
      have hdecomp : ∀ x : K, ∃ u ∈ LinearMap.ker (trSum F K r), ∃ v ∈ subF F K r, x = u + v := by
        intro x
        refine ⟨x + trSum F K r x, ?_, trSum F K r x, trSum_mem_subF hr0 hrn x, ?_⟩
        · rw [LinearMap.mem_ker, map_add, trSum_of_mem_subF (trSum_mem_subF hr0 hrn x),
            ite_eq_right_iff.mpr (fun h => ((Nat.not_even_iff_odd.mpr hodd_nr) h).elim), add_self_K F]
        · rw [add_assoc, add_self_K F, add_zero]
      have hg_split : ∀ u ∈ LinearMap.ker (trSum F K r), ∀ v ∈ subF F K r,
          g (u + v) = (u + u ^ (q ^ k)) + (α * trSum F K r (u ^ e) + (v + v ^ (q ^ k) + α * v ^ e)) ∧
          (u + u ^ (q ^ k)) ∈ LinearMap.ker (trSum F K r) ∧
          (α * trSum F K r (u ^ e) + (v + v ^ (q ^ k) + α * v ^ e)) ∈ subF F K r := by
        intro u hu v hv
        have hu_qk_ker : u ^ (q ^ k) ∈ LinearMap.ker (trSum F K r) := by
          rw [LinearMap.mem_ker]
          -- `u^(q^k)` has `trSum r (u^(q^k)) = (trSum r u)^(q^k) = 0`!
          have hcomm : trSum F K r (u ^ (q ^ k)) = (trSum F K r u) ^ (q ^ k) := by
            have hq_sum := pow_q_sum (F := F) (Finset.range (n / r)) (fun i => u ^ (q ^ (r * i))) k
            change (∑ i ∈ Finset.range (n / r), (u ^ (q ^ k)) ^ (q ^ (r * i))) =
              (∑ i ∈ Finset.range (n / r), u ^ (q ^ (r * i))) ^ (q ^ k)
            rw [hq_sum]
            apply Finset.sum_congr rfl; intro i _; rw [← pow_mul, mul_comm, pow_mul]
          rw [hcomm, LinearMap.mem_ker.mp hu, zero_pow (pow_ne_zero _ (card_F_pos (F := F)).ne')]
        have hq_add : ∀ (x y : K), (x + y) ^ (q ^ k) = x ^ (q ^ k) + y ^ (q ^ k) := pow_q_add (F := F) k
        have htr_uv : trSum F K r ((u + v) ^ e) = trSum F K r (u ^ e) + v ^ e := by
          have hexp : (u + v) ^ e = u ^ e + u ^ (q ^ k) * v + u * v ^ (q ^ k) + v ^ e := by
            dsimp only [e]; rw [pow_succ, pow_succ, pow_succ, hq_add]; ring
          rw [hexp, map_add, map_add, map_add,
            mul_comm (u ^ (q ^ k)) v, trSum_mul_left_of_mem_subF hv,
            LinearMap.mem_ker.mp hu_qk_ker, mul_zero, add_zero,
            mul_comm u (v ^ (q ^ k)), trSum_mul_left_of_mem_subF (subF_pow_mem hv _),
            LinearMap.mem_ker.mp hu, mul_zero, add_zero,
            trSum_of_mem_subF (subF_pow_mem hv e),
            ite_eq_right_iff.mpr (fun h => ((Nat.not_even_iff_odd.mpr hodd_nr) h).elim)]
        refine ⟨?_, Submodule.add_mem _ hu hu_qk_ker, ?_⟩
        · simp only [g, htr_uv]; rw [hq_add]; ring
        · exact Submodule.add_mem _
            (subF_mul_mem (subF_le_of_dvd hdr hαd) (trSum_mem_subF hr0 hrn _))
            (Submodule.add_mem _ (Submodule.add_mem _ hv (subF_pow_mem hv _))
              (subF_mul_mem (subF_le_of_dvd hdr hαd) (subF_pow_mem hv e)))
      -- Disjointness `ker (trSum r) ⊓ subF r = ⊥` (since `Odd (n / r)`).
      have hdisj : ∀ a ∈ LinearMap.ker (trSum F K r), ∀ b ∈ subF F K r, a + b = 0 → a = 0 ∧ b = 0 := by
        intro a ha b hb hab
        have htr := congrArg (trSum F K r) hab
        rw [map_add, LinearMap.mem_ker.mp ha, zero_add, map_zero, trSum_of_mem_subF hb,
          ite_eq_right_iff.mpr (fun h => ((Nat.not_even_iff_odd.mpr hodd_nr) h).elim)] at htr
        rw [htr, add_zero] at hab
        exact ⟨hab, htr⟩
      obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := hdecomp x₁
      obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := hdecomp x₂
      obtain ⟨h1eq, h1k, h1s⟩ := hg_split u₁ hu₁ v₁ hv₁
      obtain ⟨h2eq, h2k, h2s⟩ := hg_split u₂ hu₂ v₂ hv₂
      have hdiff0 : g (u₁ + v₁) + g (u₂ + v₂) = 0 := by rw [hgx, add_self_K F]
      rw [h1eq, h2eq] at hdiff0
      have hsplit0 := hdisj
        ((u₁ + u₁ ^ (q ^ k)) + (u₂ + u₂ ^ (q ^ k))) (Submodule.add_mem _ h1k h2k)
        ((α * trSum F K r (u₁ ^ e) + (v₁ + v₁ ^ (q ^ k) + α * v₁ ^ e)) +
         (α * trSum F K r (u₂ ^ e) + (v₂ + v₂ ^ (q ^ k) + α * v₂ ^ e))) (Submodule.add_mem _ h1s h2s)
        (by convert hdiff0 using 1; ring)
      -- First component gives `u₁ + u₂ ∈ ker (artinMap k) ∩ ker (trSum r) = subF d ∩ ker (trSum r) = ⊥`, so `u₁ = u₂`!
      have hu_eq : u₁ = u₂ := by
        have hu12_art : u₁ + u₂ ∈ LinearMap.ker (artinMap F K k) := by
          rw [LinearMap.mem_ker]
          change (u₁ + u₂) + (u₁ + u₂) ^ (q ^ k) = 0
          rw [pow_q_add (F := F)]
          convert hsplit0.1 using 1; ring
        rw [ker_artinMap] at hu12_art
        have hu12_subr : u₁ + u₂ ∈ subF F K r := subF_le_of_dvd hdr hu12_art
        have hu12_0 := (hdisj (u₁ + u₂) (Submodule.add_mem _ hu₁ hu₂) (u₁ + u₂) hu12_subr
          (add_self_K F (u₁ + u₂))).1
        exact (add_eq_zero_iff_eq_K F u₁ u₂).mp hu12_0
      subst hu_eq
      -- Second component gives `v₁ + v₁^(q^k) + α * v₁^e = v₂ + v₂^(q^k) + α * v₂^e`, i.e., `(v₁ + α⁻¹)^e = (v₂ + α⁻¹)^e`!
      have hv_poly_eq : v₁ + v₁ ^ (q ^ k) + α * v₁ ^ e = v₂ + v₂ ^ (q ^ k) + α * v₂ ^ e := by
        have h2 := (add_eq_zero_iff_eq_K F _ _).mp hsplit0.2
        exact add_left_cancel h2
      have hshift_eq : ∀ v : K, v + v ^ (q ^ k) + α * v ^ e = α * (v + α⁻¹) ^ e + α⁻¹ := by
        intro v
        have hαqk : α ^ (q ^ k) = α := subF_le_of_dvd (Nat.gcd_dvd_left k n) hαd
        have hinv_qk : (α⁻¹) ^ (q ^ k) = α⁻¹ := by rw [inv_pow, hαqk]
        have hexp : (v + α⁻¹) ^ e = v ^ e + v ^ (q ^ k) * α⁻¹ + v * α⁻¹ + α⁻¹ * α⁻¹ := by
          have hq_add : (v + α⁻¹) ^ (q ^ k) = v ^ (q ^ k) + α⁻¹ ^ (q ^ k) := pow_q_add (F := F) k v α⁻¹
          dsimp only [e]; rw [pow_succ, pow_succ, hq_add, hinv_qk]; ring
        rw [hexp, mul_add, mul_add, mul_add]
        have h1 : α * (v ^ (q ^ k) * α⁻¹) = v ^ (q ^ k) := by rw [mul_comm (v ^ (q ^ k)), mul_inv_cancel_left₀ hα0]
        have h2 : α * (v * α⁻¹) = v := by rw [mul_comm v, mul_inv_cancel_left₀ hα0]
        have h3 : α * (α⁻¹ * α⁻¹) = α⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hα0, one_mul]
        rw [h1, h2, h3]
        calc v + v ^ (q ^ k) + α * v ^ e
            = α * v ^ e + v ^ (q ^ k) + v + (α⁻¹ + α⁻¹) := by rw [add_self_K F]; ring
          _ = α * v ^ e + v ^ (q ^ k) + v + α⁻¹ + α⁻¹ := by ring
      rw [hshift_eq v₁, hshift_eq v₂] at hv_poly_eq
      have he_eq : (v₁ + α⁻¹) ^ e = (v₂ + α⁻¹) ^ e :=
        mul_left_cancel₀ hα0 (add_right_cancel hv_poly_eq)
      have hgcd_kr : Nat.gcd k r = d := by
        have h1 : Nat.gcd k (Nat.gcd n r) = Nat.gcd (Nat.gcd k n) r := (Nat.gcd_assoc k n r).symm
        rw [Nat.gcd_eq_right hrn, Nat.gcd_eq_left hdr] at h1
        exact h1
      have hbij_r := pow_e_bijOn_subF (F := F) (K := K) hk0 hr0 (by rwa [hgcd_kr])
      have hv_add_eq := hbij_r.2.1
        (Submodule.add_mem _ hv₁ (subF_le_of_dvd hdr (subF_inv_mem hαd)))
        (Submodule.add_mem _ hv₂ (subF_le_of_dvd hdr (subF_inv_mem hαd)))
        he_eq
      have hv_eq : v₁ = v₂ := add_right_cancel hv_add_eq
      rw [hv_eq]
    -- Since `g x = f x + c * trSum d (f x)` and `g` is injective, `f` is injective (hence bijective)!
    refine (Finite.injective_iff_bijective).mp ?_
    intro x₁ x₂ hfx
    have hgx : g x₁ = g x₂ := by rw [hf_to_g x₁, hf_to_g x₂, show f x₁ = f x₂ from hfx]
    exact hg_bij.1 hgx

end ExplicitCases

end EvenCharPermPoly
