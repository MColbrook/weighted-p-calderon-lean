module
public import CollarRieszKernel

/-! Explicit mixed derivative-word fields of the actual coherent-image
Riesz kernel. Strong operator-norm Morrey derivatives prove the literal
within-closure derivatives in either variable. No ambient derivative at
an arbitrary exterior extension and no boundary-jet certificate is used.
The zero-word integral formula is proved from the original symmetric
operator, rather than its square. Reuses the attributed Morrey/Riesz
foundations; new proof assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.SobolevLift
open scoped ENNReal InnerProductSpace Sobolev ContDiff Topology Distributions
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {m : ℕ} {Ω : Set (Space (m+1))}
variable [Boundary.C1ExtensionAtlas (m+1) Ω]
local instance : Fact (0 < m+1) := ⟨by omega⟩
local instance : Fact (1 ≤ ENNReal.ofReal (((2*(m+1) : ℕ) : ℝ))) := ⟨by
  apply ENNReal.one_le_ofReal.mpr
  exact_mod_cast (show 1 ≤ 2*(m+1) by omega)⟩
local notation "σ" => (((2*(m+1) : ℕ) : ℝ))
local notation "hmor" => WeightedCalderon.SuperquadraticSource.collarSource_dimension_lt_double (m+1) (by omega)
local notation "hconj" => WeightedCalderon.SuperquadraticSource.collarSource_double_holderConjugate (m+1) (by omega)
local notation "Y" => DerivLp (m+1) 2 Ω

 def coherentImageKernelWord (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (α β : List (Fin (m+1))) (z : Space (m+1) × Space (m+1)) : ℝ :=
  morreyOperatorWord hmor hconj A α z.1
    (readoutDenseMap L (closureEvaluationRiesz L
      (morreyOperatorWord hmor hconj A β) z.2))

 def coherentImageKernelWordDerivativeX (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (α β : List (Fin (m+1))) (z : Space (m+1) × Space (m+1)) :
    Space (m+1) →L[ℝ] ℝ :=
  ∑ i : Fin (m+1),(EuclideanSpace.proj i).smulRight
    (coherentImageKernelWord L A (α++[i]) β z)

 theorem coherentImageKernelWord_transpose
    (L : Y →L[ℝ] Y)
    (hL : ∀ F G : Y,⟪L F,G⟫_ℝ = ⟪F,L G⟫_ℝ)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (α β : List (Fin (m+1))) (x y : Space (m+1)) :
    coherentImageKernelWord L A α β (x,y) =
      coherentImageKernelWord L A β α (y,x) := by
  let eα := morreyOperatorWord hmor hconj A α
  let eβ := morreyOperatorWord hmor hconj A β
  let vα := closureEvaluationRiesz L eα x
  let vβ := closureEvaluationRiesz L eβ y
  calc
    _ = ⟪vα,L vβ⟫_ℝ := (closureEvaluationRiesz_pair L eα x (readoutDenseMap L vβ)).symm
    _ = ⟪L vα,vβ⟫_ℝ := (hL vα vβ).symm
    _ = ⟪vβ,L vα⟫_ℝ := real_inner_comm _ _
    _ = _ := closureEvaluationRiesz_pair L eβ y (readoutDenseMap L vα)

 theorem coherentImageKernelWord_contDiffOn_closure
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (α β : List (Fin (m+1))) :
    ContDiffOn ℝ ∞ (coherentImageKernelWord L A α β) (closure Ω ×ˢ closure Ω) := by
  have hα := morreyOperatorWord_contDiffOn_closure hΩ hmor hconj A hA α
  have hβ := morreyOperatorWord_contDiffOn_closure hΩ hmor hconj A hA β
  let R : ((readoutRangeClosure L).toSubmodule →L[ℝ] ℝ) →L[ℝ] Y :=
    (readoutRangeClosure L).toSubmodule.subtypeL.comp
      (InnerProductSpace.toDual ℝ (readoutRangeClosure L).toSubmodule).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hv : ContDiffOn ℝ ∞
      (closureEvaluationRiesz L (morreyOperatorWord hmor hconj A β)) (closure Ω) := by
    change ContDiffOn ℝ ∞ (fun x => R (morreyOperatorWord hmor hconj A β x)) (closure Ω)
    exact R.contDiff.comp_contDiffOn hβ
  have hx : ContDiffOn ℝ ∞
      (fun z : Space (m+1) × Space (m+1) => morreyOperatorWord hmor hconj A α z.1)
      (closure Ω ×ˢ closure Ω) := hα.comp contDiffOn_fst (fun z hz => hz.1)
  have hy : ContDiffOn ℝ ∞ (fun z : Space (m+1) × Space (m+1) => readoutDenseMap L
      (closureEvaluationRiesz L (morreyOperatorWord hmor hconj A β) z.2))
      (closure Ω ×ˢ closure Ω) :=
    ((readoutDenseMap L).contDiff.comp_contDiffOn hv).comp contDiffOn_snd (fun z hz => hz.2)
  exact hx.clm_apply hy

 theorem coherentImageKernelWord_hasFDerivWithinAt_left
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (α β : List (Fin (m+1))) (y : Space (m+1))
    {x : Space (m+1)} (hx : x ∈ closure Ω) :
    HasFDerivWithinAt (fun t => coherentImageKernelWord L A α β (t,y))
      (coherentImageKernelWordDerivativeX L A α β (x,y)) (closure Ω) x := by
  let z := readoutDenseMap L
    (closureEvaluationRiesz L (morreyOperatorWord hmor hconj A β) y)
  have hw := morreyOperatorWord_hasFDerivWithinAt_closure hΩ hmor hconj A hA α hx
  have hd := (ContinuousLinearMap.apply ℝ ℝ z).hasFDerivAt.comp_hasFDerivWithinAt x hw
  have he : coherentImageKernelWordDerivativeX L A α β (x,y) =
      (ContinuousLinearMap.apply ℝ ℝ z).comp (morreyOperatorWordDerivative hmor hconj A α x) := by
    ext w
    simp [coherentImageKernelWordDerivativeX,coherentImageKernelWord,
      morreyOperatorWordDerivative,z]
  rw [he]
  exact hd

 theorem coherentImageKernelWord_hasFDerivWithinAt_right
    (hΩ : IsOpen Ω) (L : Y →L[ℝ] Y)
    (hL : ∀ F G : Y,⟪L F,G⟫_ℝ = ⟪F,L G⟫_ℝ)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j k z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] baseRepresentative (A k z))
    (α β : List (Fin (m+1))) (x : Space (m+1))
    {y : Space (m+1)} (hy : y ∈ closure Ω) :
    HasFDerivWithinAt (fun t => coherentImageKernelWord L A α β (x,t))
      (coherentImageKernelWordDerivativeX L A β α (y,x)) (closure Ω) y := by
  have heq : (fun t => coherentImageKernelWord L A α β (x,t)) =
      (fun t => coherentImageKernelWord L A β α (t,x)) := by
    funext t
    exact coherentImageKernelWord_transpose L hL A α β x t
  rw [heq]
  exact coherentImageKernelWord_hasFDerivWithinAt_left hΩ L A hA β α x hy

 theorem coherentImageKernelWordDerivativeX_axis
    (L : Y →L[ℝ] Y)
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (α β : List (Fin (m+1))) (z : Space (m+1) × Space (m+1)) (i : Fin (m+1)) :
    coherentImageKernelWordDerivativeX L A α β z (EuclideanSpace.single i 1) =
      coherentImageKernelWord L A (α++[i]) β z := by
  simp [coherentImageKernelWordDerivativeX,PiLp.single_apply]

end WeightedCalderon.GreenSource
