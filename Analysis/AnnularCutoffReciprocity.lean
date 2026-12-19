module

public import AnnularFluxIntegration
public import GreenAnnularCorrectionSmooth

/-! Genuine annular integration by parts for the actual DJ cutoff error.
Both functions need only be smooth on the compact cutoff transition
region; the pole may lie in the plateau outside that region. A true global
smooth compact vector flux proves the antisymmetric integral identity.
There is no assumed parametrix, regularity witness or Green matching.
New proof: Codex AI. Reuses the attributed compact
integration-by-parts and actual tensor calculus foundations. -/

@[expose] public section
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace Topology

variable {n : ℕ}

 theorem linearizedCutoffRemainder_contDiffOn
    (U : Set (Space n)) (hU : IsOpen U) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ u : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) :
    ContDiffOn ℝ (⊤ : ℕ∞) (linearizedCutoffRemainder p γ a χ u) U := by
  have hL : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Space n × Space n => u z.1) (U ×ˢ univ) :=
    hu.comp contDiffOn_fst (fun _ hz => hz.1)
  exact (linearizedCutoffRemainder_joint_contDiffOn U univ hU isOpen_univ p γ a hγ ha hne χ hχ
    (fun z : Space n × Space n => u z.1) hL).comp
    (contDiff_id.prodMk (contDiff_const (c := (0 : Space n)))).contDiffOn
    (fun _ hz => ⟨hz,mem_univ _⟩)

 theorem cutoffRemainder_pair_eq_neg_two_divergence
    (U : Set (Space n)) (hU : IsOpen U) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ u v : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U)
    (x : Space n) (hx : x ∈ U) :
    v x * linearizedCutoffRemainder p γ a χ u x + u x * linearizedCutoffRemainder p γ a χ v x =
      -2 * Profile.euclideanDivergence
        (fun z => (u z * v z) • fluxDerivative p (γ z) (a z) (gradient χ z)) x := by
  let H := fun z => fluxDerivative p (γ z) (a z) (gradient χ z)
  have hud := (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hvd := (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hHd : DifferentiableAt ℝ H x :=
    (((NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical U hU p γ a hγ ha hne).clm_apply
      (NonlinearRegularity.gradient_contDiffOn_infty U hU χ hχ)).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  rw [Profile.divergence_scalar_smul (fun z => u z * v z) H x (hud.mul hvd) hHd,
    gradient_mul_of_differentiable u v x hud hvd,inner_add_left,inner_smul_left,inner_smul_left,
    euclideanDivergence_eq_partial_sum]
  dsimp only [H,linearizedCutoffRemainder]
  rw [fluxDerivative_symmetric p (γ x) (a x) (gradient u x) (gradient χ x),
    fluxDerivative_symmetric p (γ x) (a x) (gradient v x) (gradient χ x)]
  simp only [conj_trivial]
  ring

 theorem cutoffRemainder_integral_reciprocity
    (U : Set (Space n)) (hU : IsOpen U) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ U) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U)
    (hne : ∀ x ∈ U, a x ≠ 0) (χ : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ U) (hχc : HasCompactSupport χ)
    (B : Set (Space n)) (hB : IsOpen B) (hχone : ∀ x ∈ B, χ x = 1)
    (htrans : tsupport χ \ B ⊆ U)
    (u v : Space n → ℝ) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u U) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v U) :
    Integrable (fun x => v x * linearizedCutoffRemainder p γ a χ u x) ∧
    Integrable (fun x => u x * linearizedCutoffRemainder p γ a χ v x) ∧
    (∫ x, v x * linearizedCutoffRemainder p γ a χ u x) =
      -(∫ x, u x * linearizedCutoffRemainder p γ a χ v x) := by
  let C := tsupport χ \ B
  have hC : IsCompact C := hχc.diff hB
  have hEzero (w : Space n → ℝ) (x : Space n) (hx : x ∉ C) :
      linearizedCutoffRemainder p γ a χ w x = 0 :=
    cutoffRemainder_joint_zero_off_transition p γ a χ B hB hχone
      (fun z : Space n × Space n => w z.1) (x,0) hx
  have hP := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact U C hU hC htrans
    (fun x => v x * linearizedCutoffRemainder p γ a χ u x)
    (hv.mul (linearizedCutoffRemainder_contDiffOn U hU p γ a hγ ha hne χ u hχ hu))
    (fun x hx => by rw [hEzero u x hx,mul_zero])
  have hQ := BoundaryRapid.smooth_compact_of_smoothOn_zero_off_compact U C hU hC htrans
    (fun x => u x * linearizedCutoffRemainder p γ a χ v x)
    (hu.mul (linearizedCutoffRemainder_contDiffOn U hU p γ a hγ ha hne χ v hχ hv))
    (fun x hx => by rw [hEzero v x hx,mul_zero])
  have hPi : Integrable (fun x => v x * linearizedCutoffRemainder p γ a χ u x) :=
    hP.1.continuous.integrable_of_hasCompactSupport hP.2
  have hQi : Integrable (fun x => u x * linearizedCutoffRemainder p γ a χ v x) :=
    hQ.1.continuous.integrable_of_hasCompactSupport hQ.2
  let V := fun x => (u x * v x) • fluxDerivative p (γ x) (a x) (gradient χ x)
  have hV := annularFlux_smooth_compact U hU p γ a hγ ha hne χ hχ hχc B hB hχone htrans u v hu hv
  have hVzero (x : Space n) (hx : x ∉ C) : V x = 0 := by
    dsimp only [V]
    rw [cutoff_gradient_zero_off_transition χ B hB hχone x hx,map_zero,smul_zero]
  have hVsupport : tsupport V ⊆ C := by
    apply closure_minimal _ hC.isClosed
    intro x hx
    by_contra hout
    exact hx (hVzero x hout)
  have hDiv := compactFlux_integral_divergence_eq_zero V hV.1 hV.2
  have hpair (x : Space n) :
      v x * linearizedCutoffRemainder p γ a χ u x + u x * linearizedCutoffRemainder p γ a χ v x =
      -2 * Profile.euclideanDivergence V x := by
    by_cases hx : x ∈ U
    · exact cutoffRemainder_pair_eq_neg_two_divergence U hU p γ a hγ ha hne χ u v hχ hu hv x hx
    · have hnot : x ∉ C := fun h => hx (htrans h)
      have hgerm : V =ᶠ[𝓝 x] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hnot (hVsupport h))
      have hd : Profile.euclideanDivergence V x = 0 := by
        rw [euclideanDivergence_eq_partial_sum]
        apply Finset.sum_eq_zero
        intro i hi
        unfold PDE.partialDeriv
        have he : (fun y => V y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          hgerm.mono fun y hy => congrArg (fun z : Space n => z i) hy
        rw [he.fderiv_eq]
        simp
      rw [hEzero u x hnot,hEzero v x hnot,hd]
      ring
  have hi : (∫ x, v x * linearizedCutoffRemainder p γ a χ u x) +
      (∫ x, u x * linearizedCutoffRemainder p γ a χ v x) = 0 := by
    rw [← integral_add hPi hQi]
    simp_rw [hpair]
    rw [integral_const_mul,hDiv.2,mul_zero]
  exact ⟨hPi,hQi,by linarith⟩

end WeightedCalderon.GreenSource
end
