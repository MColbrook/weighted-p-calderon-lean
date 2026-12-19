module
public import FiniteCompactSmoothPartition
public import SmoothCompactHolderBounds
public import FiniteHolderSum
import Mathlib.Tactic
/-! Actual Holder readings on a compact closure are combined by a genuine
finite smooth partition. Bounds on each local reading are needed only on the
true compact intersection with the cutoff support, and are constructed there.
No overlap equality or arbitrary extension of a gradient is assumed: the SAME
AE field is preserved by the literal sum-one identity.
Attributed Mathlib partition/compact bounds and Holder calculus reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_holder_supported_product_on_compact
    {n : ℕ} (K U : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K)
    (χ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ⊆U)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {Cf γ : ℝ≥0}
    (hγ0 : 0<γ) (hγ1 : γ≤1) (hf : HolderOnWith Cf γ f (K∩U)) :
    ∃ C : ℝ≥0,HolderOnWith C γ (fun x => χ x*f x) K := by
  obtain ⟨Cχ,Mχ,hχH,hχM⟩ := exists_global_holder_bound_of_smooth_compact χ hχ hχc γ hγ1
  have hKS : IsCompact (K∩tsupport χ) :=
    hK.of_isClosed_subset (hK.isClosed.inter isClosed_closure) inter_subset_left
  have hCont : ContinuousOn f (K∩tsupport χ) :=
    (hf.continuousOn hγ0).mono (fun x hx => ⟨hx.1,hχU hx.2⟩)
  obtain ⟨b,hb⟩ := hKS.exists_bound_of_continuousOn hCont
  let Mf : ℝ≥0 := ⟨max b 0,le_max_right _ _⟩
  have hMf (x : EuclideanSpace ℝ (Fin n)) (hx : x∈K) (hxχ : χ x≠0) :
      ‖f x‖≤(Mf : ℝ) :=
    (hb x ⟨hx,subset_tsupport χ hxχ⟩).trans (le_max_left _ _)
  let C : ℝ≥0 := Mχ*Cf+Mf*Cχ
  refine ⟨C,?_⟩
  apply actual_holderOnWith_of_norm_distance_bound
  intro x hx y hy
  have hPow : 0≤dist x y^(γ : ℝ) := Real.rpow_nonneg dist_nonneg _
  have hχDiff : ‖χ x-χ y‖≤(Cχ : ℝ)*dist x y^(γ : ℝ) := by
    simpa only [dist_eq_norm] using hχH.dist_le x y
  by_cases hx0 : χ x=0
  · by_cases hy0 : χ y=0
    · simp only [hx0,hy0,zero_mul,sub_zero,norm_zero]
      positivity
    · have hχy : ‖χ y‖≤(Cχ : ℝ)*dist x y^(γ : ℝ) := by
        simpa only [hx0,zero_sub,norm_neg] using hχDiff
      calc
        ‖χ x*f x-χ y*f y‖ = ‖χ y‖*‖f y‖ := by
          simp only [hx0,zero_mul,zero_sub,norm_neg,norm_mul]
        _ ≤ ((Cχ : ℝ)*dist x y^(γ : ℝ))*(Mf : ℝ) :=
          mul_le_mul hχy (hMf y hy hy0) (norm_nonneg _) (by positivity)
        _ ≤ (C : ℝ)*dist x y^(γ : ℝ) := by
          dsimp only [C]
          simp only [NNReal.coe_add,NNReal.coe_mul]
          nlinarith only [mul_nonneg
            (mul_nonneg Mχ.coe_nonneg Cf.coe_nonneg) hPow]
  · by_cases hy0 : χ y=0
    · have hχx : ‖χ x‖≤(Cχ : ℝ)*dist x y^(γ : ℝ) := by
        simpa only [hy0,sub_zero] using hχDiff
      calc
        ‖χ x*f x-χ y*f y‖ = ‖χ x‖*‖f x‖ := by
          simp only [hy0,zero_mul,sub_zero,norm_mul]
        _ ≤ ((Cχ : ℝ)*dist x y^(γ : ℝ))*(Mf : ℝ) :=
          mul_le_mul hχx (hMf x hx hx0) (norm_nonneg _) (by positivity)
        _ ≤ (C : ℝ)*dist x y^(γ : ℝ) := by
          dsimp only [C]
          simp only [NNReal.coe_add,NNReal.coe_mul]
          nlinarith only [mul_nonneg
            (mul_nonneg Mχ.coe_nonneg Cf.coe_nonneg) hPow]
    · have hFdiff : ‖f x-f y‖≤(Cf : ℝ)*dist x y^(γ : ℝ) := by
        simpa only [dist_eq_norm] using hf.dist_le
          ⟨hx,hχU (subset_tsupport χ hx0)⟩ ⟨hy,hχU (subset_tsupport χ hy0)⟩
      rw [show χ x*f x-χ y*f y=χ x*(f x-f y)+(χ x-χ y)*f y by ring]
      calc
        _ ≤ ‖χ x*(f x-f y)‖+‖(χ x-χ y)*f y‖ := norm_add_le _ _
        _ = ‖χ x‖*‖f x-f y‖+‖χ x-χ y‖*‖f y‖ := by rw [norm_mul,norm_mul]
        _ ≤ (Mχ : ℝ)*((Cf : ℝ)*dist x y^(γ : ℝ))+
            ((Cχ : ℝ)*dist x y^(γ : ℝ))*(Mf : ℝ) :=
          add_le_add
            (mul_le_mul (hχM x) hFdiff (norm_nonneg _) Mχ.coe_nonneg)
            (mul_le_mul hχDiff (hMf y hy hy0) (norm_nonneg _) (by positivity))
        _ = (C : ℝ)*dist x y^(γ : ℝ) := by
          dsimp only [C]
          simp only [NNReal.coe_add,NNReal.coe_mul]
          ring

theorem exists_actual_holder_reading_of_finite_local_readings
    {n : ℕ} {I : Type*} [Fintype I]
    (Ω K : Set (EuclideanSpace ℝ (Fin n))) (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hΩK : Ω⊆K)
    (U : I → Set (EuclideanSpace ℝ (Fin n)))
    (hU : ∀ i,IsOpen (U i)) (hUb : ∀ i,Bornology.IsBounded (U i))
    (hCover : K⊆⋃ i,U i)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : I → EuclideanSpace ℝ (Fin n) → ℝ) (C : I → ℝ≥0) {γ : ℝ≥0}
    (hγ0 : 0<γ) (hγ1 : γ≤1)
    (hf : ∀ i,HolderOnWith (C i) γ (f i) (K∩U i))
    (hAE : ∀ i,f i =ᵐ[volume.restrict (Ω∩U i)] g) :
    ∃ (Ch : ℝ≥0) (G : EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn G K ∧ HolderOnWith Ch γ G K ∧ G =ᵐ[volume.restrict Ω] g := by
  classical
  obtain ⟨χ,hχ,hSum⟩ := exists_actual_finite_compact_smooth_partition
    K hK U hU hUb hCover
  have hLocalProduct (i : I) := exists_actual_holder_supported_product_on_compact
    K (U i) hK (χ i) (hχ i).1 (hχ i).2.1 (hχ i).2.2 (f i) hγ0 hγ1 (hf i)
  choose Cp hCp using hLocalProduct
  let G := fun x => ∑ i,χ i x*f i x
  have hHolder : HolderOnWith (∑ i,Cp i) γ G K := by
    have hh := holderWith_finset_sum (Finset.univ : Finset I)
      (fun i (x : K) => χ i x*f i x) Cp γ
      (fun i hi x y => hCp i x x.property y y.property)
    intro x hx y hy
    exact hh ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨∑ i,Cp i,G,hHolder.continuousOn hγ0,hHolder,?_⟩
  have hProductAE (i : I) :
      (fun x => χ i x*f i x) =ᵐ[volume.restrict Ω] fun x => χ i x*g x := by
    have hLocal := (ae_restrict_iff' (hΩ.inter (hU i)).measurableSet).mp (hAE i)
    filter_upwards [ae_restrict_of_ae hLocal,ae_restrict_mem hΩ.measurableSet]
      with x hx hxΩ
    by_cases hzero : χ i x=0
    · simp only [hzero,zero_mul]
    · rw [hx ⟨hxΩ,(hχ i).2.2 (subset_tsupport (χ i) hzero)⟩]
  filter_upwards [ae_all_iff.mpr hProductAE,ae_restrict_mem hΩ.measurableSet]
    with x hx hxΩ
  change (∑ i,χ i x*f i x)=g x
  simp_rw [hx]
  rw [←Finset.sum_mul,hSum x (hΩK hxΩ),one_mul]

end WeightedCalderon.CriticalRegularity
