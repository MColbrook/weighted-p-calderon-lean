module
public import NativeTwoRoomCutoffTransfer
public import TwoCutoffSymmetricSource

/-! The actual symmetric two-cutoff source block is genuinely homogeneous
on the UNION of two constant rooms. The row cutoffs move to the test
side by proved whole weak-graph locality, actual source laws apply to
the genuine commuting cutoffs, and the disjoint products annihilate the
true load. Every rough cutoff-H01 test is retained. The actual native
matrix Dirichlet inverse discharges the local source law separately.
Codex AI; attributed cutoff graph/density,
native variational inverse and real L2 multiplier proofs are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

theorem symmetricTwoCutoffSource_homogeneous
    (D : SmoothBoundedDomain (m+1))
    (A : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞
      (D.carrier : Set (Space (m+1))))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (T : Set (Space (m+1)))
    (hQ : ∀ F,∀ σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ),
      tsupport σ.toFun⊆T →
      ∀ v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))),
        variableCoeffForm (multiplicationCoefficientOperator A) (Q F)
          (cutoffH10 D.carrier.isOpen σ v)=
        loadFunctional F (cutoffH10 D.carrier.isOpen σ v))
    (V W : Opens (Space (m+1)))
    (hVD : (V : Set (Space (m+1)))⊆D.carrier)
    (hWD : (W : Set (Space (m+1)))⊆D.carrier)
    (hRoomsT : (V : Set (Space (m+1)))∪(W : Set (Space (m+1)))⊆T)
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hχV : EqOn χ.toFun (fun _ => 1) (V : Set (Space (m+1))))
    (hχW : EqOn χ.toFun (fun _ => 0) (W : Set (Space (m+1))))
    (hηV : EqOn η.toFun (fun _ => 0) (V : Set (Space (m+1))))
    (hηW : EqOn η.toFun (fun _ => 1) (W : Set (Space (m+1))))
    (hzero : ∀ x,χ.toFun x*η.toFun x=0)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (σ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hσ : tsupport σ.toFun⊆(V : Set (Space (m+1)))∪(W : Set (Space (m+1))))
    (v : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    variableCoeffForm (multiplicationCoefficientOperator A)
      (symmetricTwoCutoffSource D Q χ η F)
        (cutoffH10 D.carrier.isOpen σ v)=0 := by
  let B := variableCoeffForm (multiplicationCoefficientOperator A)
  let Mχ : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ)
  let Mη : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η)
  have hpart (κ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
      (cV cW : ℝ)
      (hκV : EqOn κ.toFun (fun _ => cV) (V : Set (Space (m+1))))
      (hκW : EqOn κ.toFun (fun _ => cW) (W : Set (Space (m+1))))
      (hκρ : ∀ x,κ.toFun x*ρ.toFun x=0) :
      B (cutoffH10 D.carrier.isOpen κ
        (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ρ) F)))
          (cutoffH10 D.carrier.isOpen σ v)=0 := by
    let f := mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ρ) F
    calc
      _ = B (Q f) (cutoffH10 D.carrier.isOpen κ
          (cutoffH10 D.carrier.isOpen σ v)) :=
        matrix_form_cutoff_transfer_on_two_rooms D V W hVD hWD A κ cV cW
          hκV hκW (Q f) σ hσ v
      _ = B (Q f) (cutoffH10 D.carrier.isOpen σ
          (cutoffH10 D.carrier.isOpen κ v)) := by rw [cutoffH10_commute D κ σ v]
      _ = loadFunctional f (cutoffH10 D.carrier.isOpen σ
          (cutoffH10 D.carrier.isOpen κ v)) :=
        hQ f σ (hσ.trans hRoomsT) (cutoffH10 D.carrier.isOpen κ v)
      _ = loadFunctional f (cutoffH10 D.carrier.isOpen κ
          (cutoffH10 D.carrier.isOpen σ v)) := by rw [cutoffH10_commute D σ κ v]
      _ = 0 := load_cutoff_eq_zero_of_disjoint_product D κ ρ hκρ F
        (cutoffH10 D.carrier.isOpen σ v)
  have h1 := hpart χ η 1 0 hχV hχW hzero
  have h2 := hpart η χ 0 1 hηV hηW (fun x => by rw [mul_comm,hzero x])
  change B (cutoffH10 D.carrier.isOpen χ (Q (Mη F)) +
    cutoffH10 D.carrier.isOpen η (Q (Mχ F))) (cutoffH10 D.carrier.isOpen σ v)=0
  rw [map_add,ContinuousLinearMap.add_apply,h1,h2,zero_add]

end WeightedCalderon.PhysicalExterior
