module
public import ContinuousBoundaryWindowSource
public import CollarReadoutZeroTrace

/-! True L2 reciprocity of the SAME real cutoff in both slots of the
actual weighted window inverse. It follows from the actual all-form
source identity and the proved H10 cutoff base, with source support
derived from the real cutoff. No global H1 or symmetry certificate is
assumed for the weighted completion. Imported variational/readout proofs
retain attribution. New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.SuperquadraticSource
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped ENNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
variable (D : SmoothBoundedDomain (m+1)) (C : ℝ) (hp : 2 < p) (hC : 0 ≤ C)
    (γ : Space (m+1) → ℝ) (a : Space (m+1) → Space (m+1))
    (hγm : AEStronglyMeasurable γ (domainMeasure D.carrier))
    (hγnonneg : ∀ᵐ x ∂domainMeasure D.carrier,0 ≤ γ x)
    (hγC : ∀ᵐ x ∂domainMeasure D.carrier,γ x ≤ C)
    (ha : MemLp a (ENNReal.ofReal p) (domainMeasure D.carrier))
local notation "M" => WeightedCompletion.weightedGradientClosure
  (μ := (volume : Measure (Space (m+1)))) (Ω := (D.carrier : Set (Space (m+1))))
  C hp hC γ a hγm hγnonneg hγC ha
local notation "etest" => testEmbedding D C hp hC γ a hγm hγnonneg hγC ha
local notation "edense" => testEmbedding_denseRange D C hp hC γ a hγm hγnonneg hγC ha

 theorem window_source_same_cutoff_reciprocity
    (V : Set (Space (m+1))) (hV : IsOpen V)
    (I : (M).toSubmodule →L[ℝ] H¹(V))
    (hi : ∀ φ : SmoothTest D.carrier,I (etest φ) = testRestriction D V hV φ)
    (χ : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) (hχ : tsupport χ.toFun ⊆ V) :
    let T := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
    let Rχ := cutoffReadoutH10 D V hV χ hχ etest edense I hi
    let Mχ : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
        DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) := mulLpLeft (testFunctionLpTop χ)
    ∀ F H : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))),
      ⟪baseCoordCLM (Rχ (T (Mχ F))),H⟫_ℝ = ⟪F,baseCoordCLM (Rχ (T (Mχ H)))⟫_ℝ := by
  let T := windowSourceOperator D C hp hC γ a hγm hγnonneg hγC ha V I
  let Rχ := cutoffReadoutH10 D V hV χ hχ etest edense I hi
  let Mχ : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) := mulLpLeft (testFunctionLpTop χ)
  have hpair (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) (z : (M).toSubmodule) :
      ⟪T (Mχ F),z⟫_ℝ = ⟪F,baseCoordCLM (Rχ z)⟫_ℝ := by
    have hs : ∀ᵐ x ∂domainMeasure D.carrier,x ∉ V → Mχ F x = 0 := by
      filter_upwards [mulLpLeft_apply_ae (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F,
        testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) χ] with x hm hχx hx
      change mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F x = 0
      rw [hm,hχx,image_eq_zero_of_notMem_tsupport (fun ht => hx (hχ ht)),zero_mul]
    have hp := (window_source_equation_global D C hp hC γ a hγm hγnonneg hγC ha V hV I (Mχ F) hs z).2
    calc
      _ = ∫ x,Mχ F x*wkpBaseCoordinateCLM (I z) x ∂domainMeasure D.carrier := hp
      _ = ∫ x,⟪F x,baseCoordCLM (Rχ z) x⟫_ℝ ∂domainMeasure D.carrier := by
        apply integral_congr_ae
        filter_upwards [cutoffReadoutH10_base D V hV χ hχ etest edense I hi z,
          mulLpLeft_apply_ae (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F,
          testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) χ] with x hb hm hχx
        change Mχ F x*wkpBaseCoordinateCLM (I z) x = _
        change baseCoordCLM (Rχ z) x = χ.toFun x*wkpBaseCoordinateCLM (I z) x at hb
        change Mχ F x = testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ x*F x at hm
        rw [hm,hχx,hb]
        simp only [Real.inner_apply]
        ring
      _ = _ := (L2.inner_def _ _).symm
  dsimp only
  intro F H
  calc
    _ = ⟪H,baseCoordCLM (Rχ (T (Mχ F)))⟫_ℝ := real_inner_comm _ _
    _ = ⟪T (Mχ H),T (Mχ F)⟫_ℝ := (hpair H (T (Mχ F))).symm
    _ = ⟪T (Mχ F),T (Mχ H)⟫_ℝ := real_inner_comm _ _
    _ = _ := hpair F (T (Mχ H))

end WeightedCalderon.SuperquadraticSource
