module

public import UniformTestForcing
public import AnnularFluxIntegration
public import LocalC1TestPairing

/-! True local formal self-adjointness of the literal DJ divergence on
smooth compact tests. The other function needs only be smooth on the
open test region. A genuine smooth compact Wronskian flux and its zero
Lebesgue divergence integral prove the identity; no global H1/L2 flux or
regularity outside the region is assumed. The actual compact forcing is
constructed by UniformTestForcing. New proof: Codex AI;
reuses attributed DJ calculus, supported smooth gluing, and compact IBP. -/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.CompactTest
open scoped InnerProductSpace Topology
variable {n : ℕ}

 theorem smooth_local_linearized_test_pairing
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0)
    (u : Space n → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (φ : TestFunctionOn n Ω) :
    Integrable (fun x => u x * uniformTestForcing Ω hΩ p γ a hγ ha hne φ x) ∧
    Integrable (fun x => (-(∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x)) * φ.1.toFun x) ∧
    (∫ x, u x * uniformTestForcing Ω hΩ p γ a hγ ha hne φ x) =
      ∫ x, (-(∑ i : Fin n, PDE.partialDeriv i
        (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x)) * φ.1.toFun x := by
  let T : SmoothTest (⟨Ω,hΩ⟩ : TopologicalSpace.Opens (Space n)) := uniformTestForcing Ω hΩ p γ a hγ ha hne φ
  change Integrable (fun x => u x * T x) ∧
    Integrable (fun x => (-(∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x)) * φ.1.toFun x) ∧
    (∫ x, u x * T x) = ∫ x, (-(∑ i : Fin n, PDE.partialDeriv i
      (fun z => fluxDerivative p (γ z) (a z) (gradient u z) i) x)) * φ.1.toFun x
  let v : Space n → ℝ := φ.1.toFun
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) v Ω := φ.1.contDiff.contDiffOn
  let A := fun x => fluxDerivative p (γ x) (a x)
  let U := fun x => A x (gradient u x)
  let V := fun x => A x (gradient v x)
  have hA := NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical Ω hΩ p γ a hγ ha hne
  have hU : ContDiffOn ℝ (⊤ : ℕ∞) U Ω :=
    hA.clm_apply (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u hu)
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) V Ω :=
    hA.clm_apply (NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ v hv)
  let L := fun x => -(∑ i : Fin n, PDE.partialDeriv i (fun z => U z i) x)
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) L Ω := by
    apply ContDiffOn.neg
    apply ContDiffOn.sum
    intro i hi
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hU
    intro x hx
    exact ((hc.contDiffAt (hΩ.mem_nhds hx)).partialDeriv i (by simp)).contDiffWithinAt
  let Z := fun x => u x • V x + (-v x) • U x
  have hZlocal : ContDiffOn ℝ (⊤ : ℕ∞) Z Ω :=
    (hu.smul hV).add (hv.neg.smul hU)
  have hZzero (x : Space n) (hx : x ∉ tsupport v) : Z x = 0 := by
    have hg : gradient v x = 0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]
    have hz : v x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp only [Z,V,hg,map_zero,smul_zero,hz,neg_zero,zero_smul,add_zero]
  have hZ := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact Ω (tsupport v)
    hΩ φ.1.hasCompactSupport φ.2 Z hZlocal hZzero
  have hZsupp : tsupport Z ⊆ tsupport v := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hout
    exact hx (hZzero x hout)
  have hdiv := compactFlux_integral_divergence_eq_zero Z hZ.1 hZ.2
  have hP : Integrable (fun x => u x * T x) :=
    functionPairing_integrable_on_domain u hu.continuousOn (T)
  let φt : SmoothTest (⟨Ω,hΩ⟩ : TopologicalSpace.Opens (Space n)) := ⟨φ.1.toFun,φ.1.contDiff,φ.1.hasCompactSupport,φ.2⟩
  have hQ : Integrable (fun x => L x * v x) := functionPairing_integrable_on_domain L hL.continuousOn φt
  have hid (x : Space n) :
      u x * T x - L x * v x =
        -Profile.euclideanDivergence Z x := by
    by_cases hx : x ∈ Ω
    · have hud := (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      have hvd := (hv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      have hUd := (hU.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      have hVd := (hV.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
      have he := euclideanDivergence_add (fun z => u z • V z) (fun z => (-v z) • U z) x
        (hud.smul hVd) (hvd.neg.smul hUd)
      rw [Profile.divergence_scalar_smul u V x hud hVd,
        Profile.divergence_scalar_smul (fun z => -v z) U x hvd.neg hUd] at he
      have hgneg : gradient (fun z => -v z) x = -gradient v x := by
        have hd : fderiv ℝ (fun z => -v z) x = -fderiv ℝ v x := by
          convert! (hvd.hasFDerivAt.neg).fderiv using 1
        apply (InnerProductSpace.toDual ℝ (Space n)).injective
        simpa only [map_neg,toDual_gradient] using hd
      rw [hgneg,inner_neg_left] at he
      have hsym : ⟪gradient u x,V x⟫_ℝ = ⟪gradient v x,U x⟫_ℝ :=
        fluxDerivative_symmetric p (γ x) (a x) (gradient u x) (gradient v x)
      rw [hsym] at he
      rw [show T x = -(∑ i : Fin n, PDE.partialDeriv i (fun z => uniformTestFlux p γ a φ z i) x) from
        uniformTestForcing_apply Ω hΩ p γ a hγ ha hne φ x]
      have heV : (∑ i : Fin n, PDE.partialDeriv i (fun z => uniformTestFlux p γ a φ z i) x) =
          Profile.euclideanDivergence V x := (euclideanDivergence_eq_partial_sum V x).symm
      rw [heV]
      change u x * (-Profile.euclideanDivergence V x) - L x * v x = -Profile.euclideanDivergence Z x
      change Profile.euclideanDivergence Z x = _ at he
      have hLU : L x = -Profile.euclideanDivergence U x := by rw [euclideanDivergence_eq_partial_sum]
      rw [hLU]
      rw [he]
      ring
    · have hvzero : v x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (φ.2 h))
      have hPzero : T x = 0 :=
        image_eq_zero_of_notMem_tsupport (f := (T : Space n → ℝ)) (fun h => hx (T.tsupport_subset h))
      have hgerm : Z =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (φ.2 (hZsupp h)))
      have hd : Profile.euclideanDivergence Z x = 0 := by
        rw [euclideanDivergence_eq_partial_sum]
        apply Finset.sum_eq_zero
        intro i hi
        unfold PDE.partialDeriv
        have he : (fun y => Z y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          hgerm.mono fun y hy => congrArg (fun z : Space n => z i) hy
        rw [he.fderiv_eq]
        simp
      rw [hPzero,hvzero,hd]
      ring
  have heq : (∫ x, u x * T x) - (∫ x, L x * v x) = 0 := by
    rw [← integral_sub hP hQ]
    simp_rw [hid]
    rw [integral_neg,hdiv.2,neg_zero]
  exact ⟨hP,hQ,sub_eq_zero.mp heq⟩

end WeightedCalderon.GreenSource
end
