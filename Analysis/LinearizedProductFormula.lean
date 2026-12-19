module

public import ApproximationCalculus
public import NoncriticalTensorSmoothness

/-! Literal gradient/divergence product identities for the actual DJ
conductivity. These will identify the genuine compact annular forcing
in a Green parametrix; no parametrix, PDE or Green-law certificate is
assumed. Reuses Mathlib Frechet product rules and the previously checked
Profile.divergence_scalar_smul and fluxDerivative_symmetric identities.
New proof: Codex AI. -/

@[expose] public section
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace WeightedCalderon.GreenSource
open MeasureTheory Filter Set SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem
open scoped InnerProductSpace ENNReal Sobolev Topology

variable {n : ℕ}

 theorem euclideanDivergence_eq_partial_sum (F : Space n → Space n) (x : Space n) :
    Profile.euclideanDivergence F x = ∑ i : Fin n, PDE.partialDeriv i (fun y => F y i) x := by
  unfold Profile.euclideanDivergence PDE.partialDeriv
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext j
  simp [EuclideanSpace.basisFun_apply]

 theorem gradient_mul_of_differentiable (f g : Space n → ℝ) (x : Space n)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x = f x • gradient g x + g x • gradient f x := by
  have hd : fderiv ℝ (fun y => f y * g y) x = f x • fderiv ℝ g x + g x • fderiv ℝ f x := by
    convert! (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv using 1
  apply (InnerProductSpace.toDual ℝ (Space n)).injective
  simpa only [map_add,map_smul,toDual_gradient] using hd

 theorem euclideanDivergence_add (F H : Space n → Space n) (x : Space n)
    (hF : DifferentiableAt ℝ F x) (hH : DifferentiableAt ℝ H x) :
    Profile.euclideanDivergence (fun y => F y + H y) x =
      Profile.euclideanDivergence F x + Profile.euclideanDivergence H x := by
  have hcoord (i : Fin n) : fderiv ℝ (fun y => (F y+H y) i) x =
      fderiv ℝ (fun y => F y i) x + fderiv ℝ (fun y => H y i) x := by
    convert! ((Profile.hasFDerivAt_component F x hF i).add
      (Profile.hasFDerivAt_component H x hH i)).fderiv using 1
    rw [Profile.fderiv_component F x hF i,Profile.fderiv_component H x hH i]
  unfold Profile.euclideanDivergence
  simp_rw [hcoord,ContinuousLinearMap.add_apply]
  exact Finset.sum_add_distrib

 theorem linearizedDivergence_mul
    (Ω : Set (Space n)) (hΩ : IsOpen Ω) (p : ℝ)
    (γ : Space n → ℝ) (a : Space n → Space n)
    (hγ : ContDiffOn ℝ (⊤ : ℕ∞) γ Ω) (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω)
    (hne : ∀ x ∈ Ω, a x ≠ 0) (χ u : Space n → ℝ)
    (hχ : ContDiffOn ℝ (⊤ : ℕ∞) χ Ω) (hu : ContDiffOn ℝ (⊤ : ℕ∞) u Ω)
    (x : Space n) (hx : x ∈ Ω) :
    (∑ i : Fin n, PDE.partialDeriv i
      (fun y => fluxDerivative p (γ y) (a y) (gradient (fun z => χ z * u z) y) i) x) =
      χ x * (∑ i : Fin n, PDE.partialDeriv i
        (fun y => fluxDerivative p (γ y) (a y) (gradient u y) i) x) +
      u x * (∑ i : Fin n, PDE.partialDeriv i
        (fun y => fluxDerivative p (γ y) (a y) (gradient χ y) i) x) +
      2 * ⟪gradient χ x,fluxDerivative p (γ x) (a x) (gradient u x)⟫_ℝ := by
  let A := fun y => fluxDerivative p (γ y) (a y)
  let F := fun y => A y (gradient u y)
  let H := fun y => A y (gradient χ y)
  have hA := NonlinearRegularity.fluxDerivative_contDiffOn_of_noncritical Ω hΩ p γ a hγ ha hne
  have hgradU := NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ u hu
  have hgradχ := NonlinearRegularity.gradient_contDiffOn_infty Ω hΩ χ hχ
  have hF : DifferentiableAt ℝ F x :=
    ((hA.clm_apply hgradU).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hH : DifferentiableAt ℝ H x :=
    ((hA.clm_apply hgradχ).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hχd : DifferentiableAt ℝ χ x := (hχ.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hud : DifferentiableAt ℝ u x := (hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hgerm : (fun y => A y (gradient (fun z => χ z * u z) y)) =ᶠ[𝓝 x]
      (fun y => χ y • F y + u y • H y) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    rw [gradient_mul_of_differentiable χ u y
      ((hχ.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
      ((hu.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)),map_add,map_smul,map_smul]
  have hdiv : Profile.euclideanDivergence (fun y => A y (gradient (fun z => χ z * u z) y)) x =
      Profile.euclideanDivergence (fun y => χ y • F y + u y • H y) x := by
    unfold Profile.euclideanDivergence
    apply Finset.sum_congr rfl
    intro i hi
    have he : (fun y => A y (gradient (fun z => χ z * u z) y) i) =ᶠ[𝓝 x]
        (fun y => (χ y • F y + u y • H y) i) :=
      hgerm.mono fun y hy => congrArg (fun z : Space n => z i) hy
    rw [he.fderiv_eq]
  simp_rw [← euclideanDivergence_eq_partial_sum]
  change Profile.euclideanDivergence (fun y => A y (gradient (fun z => χ z * u z) y)) x =
    χ x * Profile.euclideanDivergence F x + u x * Profile.euclideanDivergence H x +
      2 * ⟪gradient χ x,A x (gradient u x)⟫_ℝ
  rw [hdiv]
  calc
    _ = Profile.euclideanDivergence (fun y => χ y • F y) x +
        Profile.euclideanDivergence (fun y => u y • H y) x :=
      euclideanDivergence_add (fun y => χ y • F y) (fun y => u y • H y) x
        (hχd.smul hF) (hud.smul hH)
    _ = (⟪gradient χ x,F x⟫_ℝ + χ x * Profile.euclideanDivergence F x) +
        (⟪gradient u x,H x⟫_ℝ + u x * Profile.euclideanDivergence H x) := by
      rw [Profile.divergence_scalar_smul χ F x hχd hF,
        Profile.divergence_scalar_smul u H x hud hH]
    _ = _ := by
      dsimp only [F,H,A]
      rw [fluxDerivative_symmetric p (γ x) (a x) (gradient u x) (gradient χ x)]
      ring
end WeightedCalderon.GreenSource
end
