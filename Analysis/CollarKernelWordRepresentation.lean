module
public import CollarKernelWordJets

/-! True L2 integral representation of the explicit zero-word member of
one coherent-image kernel family. The same real cutoff acts in both
source and observation slots. All L2 sources are allowed, including
sources whose support approaches the boundary. The argument uses actual
Riesz and operator reciprocity, with no supplied kernel identity.
New proof assembly: Codex AI; prior attributed
Mathlib/PDEAtlas/Morrey/Riesz foundations are reused. -/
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

 theorem coherentImageKernelWord_zero_column_ae
    (L : Y →L[ℝ] Y) (hL : ∀ F G : Y,⟪L F,G⟫_ℝ = ⟪F,L G⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun y => ψ.toFun y*z.val y)
    (x : Space (m+1)) :
    (fun y => coherentImageKernelWord L A [] [] (x,y))
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
        fun y => ψ.toFun y*L (closureEvaluationRiesz L (morreyOperatorWord hmor hconj A []) x) y := by
  let e := morreyOperatorWord hmor hconj A []
  let v := closureEvaluationRiesz L e x
  have hz := (morreySourceBase_ae hmor hconj (by decide : 1 ≤ 0+1)
    (A 0) (readoutDenseMap L v)).trans (hA 0 (readoutDenseMap L v))
  filter_upwards [hz] with y hy
  exact (coherentImageKernelWord_transpose L hL A [] [] x y).trans hy

 theorem coherentImageKernelWord_zero_integral
    (L : Y →L[ℝ] Y) (hL : ∀ F G : Y,⟪L F,G⟫_ℝ = ⟪F,L G⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun y => ψ.toFun y*z.val y)
    (x : Space (m+1)) (F : Y) :
    Integrable (fun y => F y*coherentImageKernelWord L A [] [] (x,y))
      (SobolevSpace.domainMeasure (m+1) Ω) ∧
    (∫ y,F y*coherentImageKernelWord L A [] [] (x,y)
      ∂SobolevSpace.domainMeasure (m+1) Ω) =
      morreyOperatorWord hmor hconj A [] x
        (readoutDenseMap L (mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F)) := by
  let e := morreyOperatorWord hmor hconj A []
  let v := closureEvaluationRiesz L e x
  let Mψ : Y →L[ℝ] Y := mulLpLeft (testFunctionLpTop (Ω := Ω) ψ)
  have hKAE := coherentImageKernelWord_zero_column_ae L hL ψ A hA x
  have hprod : (fun y => ⟪(Mψ F) y,L v y⟫_ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
        fun y => F y*coherentImageKernelWord L A [] [] (x,y) := by
    filter_upwards [hKAE,mulLpLeft_apply_ae (testFunctionLpTop (Ω := Ω) ψ) F,
      testFunctionLpTop_apply_ae (Ω := Ω) ψ] with y hky hmy hψy
    change ⟪(mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F) y,L v y⟫_ℝ = _
    rw [hmy,hψy,hky]
    simp only [Real.inner_apply]
    ring
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) (Mψ F) (L v)).congr hprod,?_⟩
  calc
    _ = ⟪Mψ F,L v⟫_ℝ := (integral_congr_ae hprod).symm.trans (L2.inner_def _ _).symm
    _ = ⟪L (Mψ F),v⟫_ℝ := (hL (Mψ F) v).symm
    _ = ⟪v,L (Mψ F)⟫_ℝ := real_inner_comm _ _
    _ = _ := closureEvaluationRiesz_pair L e x (readoutDenseMap L (Mψ F))

 theorem coherentImageKernelWord_zero_represents_original
    (L : Y →L[ℝ] Y) (hL : ∀ F G : Y,⟪L F,G⟫_ℝ = ⟪F,L G⟫_ℝ)
    (ψ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (A : (j : ℕ) → (readoutRangeClosure L).toSubmodule →L[ℝ]
      W^{j+1,ENNReal.ofReal σ}(Ω))
    (hA : ∀ j z,baseRepresentative (A j z)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω] fun y => ψ.toFun y*z.val y)
    (F : Y) :
    (fun x => ∫ y,F y*coherentImageKernelWord L A [] [] (x,y)
      ∂SobolevSpace.domainMeasure (m+1) Ω)
      =ᵐ[SobolevSpace.domainMeasure (m+1) Ω]
        fun x => ψ.toFun x*L (mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F) x := by
  let z := readoutDenseMap L (mulLpLeft (testFunctionLpTop (Ω := Ω) ψ) F)
  have he := (morreySourceBase_ae hmor hconj (by decide : 1 ≤ 0+1) (A 0) z).trans (hA 0 z)
  filter_upwards [he] with x hx
  exact (coherentImageKernelWord_zero_integral L hL ψ A hA x F).2.trans hx

end WeightedCalderon.GreenSource
