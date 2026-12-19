module
public import NativeCutoffConstantWindow
public import PDE.Analysis.MeasureTheory.Lp.MultiplierPairing

/-! The actual selfadjoint two-cutoff block of a true H01 source map.
Both source and row multipliers are the genuine native cutoff operators.
Actual L2 cutoff pairing proves reciprocity; actual weak-graph uniqueness
proves cutoff commutation. Disjoint real cutoff products annihilate the
literal load pairing. These algebraic facts do not yet assert that the
block is homogeneous or has a kernel.
Codex AI; native same-cutoff reciprocity strategy
and pinned real L2 pairing/graph uniqueness are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.PhysicalExterior
open SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.GreenSource
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Sobolev InnerProductSpace Distributions
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}

def symmetricTwoCutoffSource
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ)) :
    DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))) :=
  (cutoffH10 D.carrier.isOpen χ).comp
      (Q.comp (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η))) +
  (cutoffH10 D.carrier.isOpen η).comp
      (Q.comp (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ)))

theorem symmetricTwoCutoffSource_selfadjoint
    (D : SmoothBoundedDomain (m+1))
    (Q : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1))))
    (hQ : ∀ F H,⟪baseCoordCLM (Q F),H⟫_ℝ=⟪F,baseCoordCLM (Q H)⟫_ℝ)
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (F H : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) :
    ⟪baseCoordCLM (symmetricTwoCutoffSource D Q χ η F),H⟫_ℝ =
      ⟪F,baseCoordCLM (symmetricTwoCutoffSource D Q χ η H)⟫_ℝ := by
  have hcross (κ ρ : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
      (f h : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1)))) :
      ⟪baseCoordCLM (cutoffH10 D.carrier.isOpen κ
        (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ρ) f))),h⟫_ℝ =
      ⟪f,baseCoordCLM (cutoffH10 D.carrier.isOpen ρ
        (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) κ) h)))⟫_ℝ := by
    rw [baseCoordCLM_cutoffH10,baseCoordCLM_cutoffH10]
    change ⟪testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) κ •
      baseCoordCLM (Q (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) ρ • f)),h⟫_ℝ = _
    rw [Lp.inner_lpSMul_left,hQ,Lp.inner_lpSMul_left]
    rfl
  change ⟪baseCoordCLM
    (cutoffH10 D.carrier.isOpen χ (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η) F)) +
     cutoffH10 D.carrier.isOpen η (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) F))),H⟫_ℝ = _
  rw [map_add,inner_add_left]
  change _=⟪F,baseCoordCLM
    (cutoffH10 D.carrier.isOpen χ (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η) H)) +
     cutoffH10 D.carrier.isOpen η (Q (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) H)))⟫_ℝ
  rw [map_add,inner_add_right,hcross χ η F H,hcross η χ F H,add_comm]

theorem cutoffH10_commute
    (D : SmoothBoundedDomain (m+1))
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    cutoffH10 D.carrier.isOpen χ (cutoffH10 D.carrier.isOpen η u) =
      cutoffH10 D.carrier.isOpen η (cutoffH10 D.carrier.isOpen χ u) := by
  apply baseCoordCLM_injective D.carrier.isOpen
  rw [baseCoordCLM_cutoffH10,baseCoordCLM_cutoffH10,
    baseCoordCLM_cutoffH10,baseCoordCLM_cutoffH10]
  apply Lp.ext
  filter_upwards
    [Lp.coeFn_lpSMul (r := 2) (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ)
      (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η • baseCoordCLM u),
     Lp.coeFn_lpSMul (r := 2) (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η) (baseCoordCLM u),
     Lp.coeFn_lpSMul (r := 2) (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η)
      (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ • baseCoordCLM u),
     Lp.coeFn_lpSMul (r := 2) (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) χ) (baseCoordCLM u)]
    with x hχη hη hηχ hχ
  rw [hχη,hηχ]
  simp only [Pi.smul_apply',smul_eq_mul]
  rw [hη,hχ]
  simp only [Pi.smul_apply',smul_eq_mul]
  ring

theorem load_cutoff_eq_zero_of_disjoint_product
    (D : SmoothBoundedDomain (m+1))
    (χ η : 𝓓((⊤ : Opens (Space (m+1))),ℝ))
    (hzero : ∀ x,χ.toFun x*η.toFun x=0)
    (F : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (u : Wkp0SpaceOn (m+1) 1 (2 : ENNReal) (D.carrier : Set (Space (m+1)))) :
    loadFunctional (mulLpLeft (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η) F)
      (cutoffH10 D.carrier.isOpen χ u)=0 := by
  rw [loadFunctional_apply,L2.inner_def]
  calc
    _ = ∫ _ : Space (m+1),(0 : ℝ)
        ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))) := by
      apply integral_congr_ae
      filter_upwards
        [mulLpLeft_apply_ae (testFunctionLpTop (Ω := (D.carrier : Set (Space (m+1)))) η) F,
         testFunctionLpTop_apply_ae (Ω := (D.carrier : Set (Space (m+1)))) η,
         cutoffCLM_base_apply_ae χ u.val] with x hm hη hc
      change baseCoordCLM (cutoffH10 D.carrier.isOpen χ u) x =
        χ.toFun x*baseCoordCLM u x at hc
      rw [hm,hη,hc]
      simp only [RCLike.inner_apply,conj_trivial,WithLp.ofLp_smul,smul_eq_mul]
      calc
        _ = (χ.toFun x*η.toFun x)*(F x*baseCoordCLM u x) := by ring
        _ = 0 := by rw [hzero x,zero_mul]
    _ = 0 := by simp

end WeightedCalderon.PhysicalExterior
