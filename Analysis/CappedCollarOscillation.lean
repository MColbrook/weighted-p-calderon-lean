module

public import CappedCollarCoefficient
public import PDE.Elliptic.Regularity.Interior.DeGiorgi.Forcing.RangeDecay

/-!
# Uniform actual component oscillation on true capped-gradient collars

Every source input is the actual capped weighted H1 weak PDE and energy.
Actual comparison coefficients and signed native gradient states are
constructed. On an explicitly given true gradient collar, the literal
full coefficient equals its actual uniformly elliptic clipped field.
The true inhomogeneous native equation therefore has geometric essential
range decay, including the actual R² forcing contribution. All decay and
load constants precede the domain, epsilon/L, state and collar radius.
This works for all p>1 once the displayed collar holds; it does not assert
the still separate original or boundary gradient continuity theorem.
Author: Codex AI; reuse PDEAtlas Team's Apache2.0
Forcing.RangeDecay at commit 5667695a5658fd715b2b0066e961f33fe056b258.
-/

@[expose] public noncomputable section

namespace WeightedCalderon.CriticalRegularity

open MeasureTheory Set Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem exists_actual_capped_component_geometric_decay_on_collar {n : ℕ} [Fact (0 < n)]
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hbc : HasCompactSupport b)
    (E0 : ℝ) (hE0 : 0 ≤ E0)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then SobolevSpace.Inequalities.pStar n 2 else 4 : NNReal))
    {k0 : ℝ} (hθk : θ ≤ k0) :
    ∃ B0 ρ C B : ℝ,0 < B0 ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < C ∧ 0 ≤ B ∧
      ∀ (V : Set (EuclideanSpace ℝ (Fin n))) [hAtlas : SobolevSpace.Boundary.C1ExtensionAtlas n V]
        (hVK : closure V ⊆ K),
      ∀ ε L : ℝ,0 < ε → ε ≤ 1 → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ w : Wkp0SpaceOn n 1 2 Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w) (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U w x ∂domainMeasure n Ω)=0) →
      (∫ x,nativeCappedRelativeSize p ε L U x ∂domainMeasure n Ω) ≤ E0 →
      ∃ (W : WkpSpaceOn n 2 2 V) (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W=
          restrictCLM hAtlas.isOpen.measurableSet (subset_closure.trans (hVK.trans hKΩ)) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V]
          wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B0 ∧
        (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
          EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧ ∀ s : ℝ,|s| ≤ 1 → ∀ i : Fin n,
          ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),0 < R → ball z R ⊆ V →
          (∀ᵐ x ∂volume.restrict (ball z R),k0*nativeMaximumComponentAmplitude (domainMeasure n V) Q ≤
            ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖) →
          ∀ j : ℕ,∃ d : ℝ,∀ᵐ x ∂volume.restrict (ball z ((1/4 : ℝ)^j*R)),
            |wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) •
              partialDerivCLM i W) x-d| ≤ ρ^j*(1+C*R^2*B))) := by
  obtain ⟨B0,α,Λ,M,α0,hB0,hα,hΛ,hM,_,hSystem⟩ :=
    exists_actual_maximum_component_normalized_capped_gradient_system hΩ hΩb hΩne K hK hKΩ
      p θ hp hθ hθ1 b hb hbc E0 hE0
  obtain ⟨ρ,C,hρ,hρ1,hC,hDecay⟩ := exists_geometric_oscillation_decay_of_bounded_load hq2 hq hα hΛ
  refine ⟨B0,ρ,C,M*Real.sqrt (n : ℝ),hB0,hρ,hρ1,hC,mul_nonneg hM (Real.sqrt_nonneg _),?_⟩
  intro V hAtlas hVK ε L hε hε1 hL U hweak henergy
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hcase⟩ := hSystem V hVK ε L hε hε1 hL U hweak henergy
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hcase with hz | ⟨hμ,A,D,F,hA,hD,hDnorm,hDell,_,_,_,hSigned⟩
  · exact Or.inl hz
  refine Or.inr ⟨hμ,?_⟩
  intro s hs i z R hR hz hCollar j
  obtain ⟨heq,hvalue,hload,_⟩ := hSigned s hs i
  let u := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM i W
  let f := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F i
  let v : WkpSpaceOn n 1 2 (ball z R) := restrictCLM isOpen_ball.measurableSet hz u
  let a (j k : Fin n) : DerivLp n ∞ (ball z R) := restrictDerivLp hz (A j k)
  let g : DerivLp n 2 (ball z R) := restrictDerivLp hz f
  obtain ⟨haNorm,haEll⟩ := capped_relative_coefficients_uniform_elliptic_on_component_collar hz W Q
    p ε L θ α0 k0 hθ.le hθk (fun x => Real.exp (b x)) hQcap hCollar A D hA hD hDnorm hDell
  have heqv : IsInteriorWeakDivergenceSolution a g v := heq.restrict isOpen_ball hz
  have hgv : ∀ᵐ x ∂domainMeasure n (ball z R),‖g x‖ ≤ M*Real.sqrt (n : ℝ) := by
    filter_upwards [restrictDerivLp_apply_ae hz f,
      hload.filter_mono (ae_mono (domainMeasure_le hz))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hbase : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n (ball z R)]
      wkpBaseCoordinateCLM u := restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  have hvBound : ∀ᵐ x ∂volume.restrict (ball z R),|wkpBaseCoordinateCLM v x-0| ≤ 1 := by
    filter_upwards [hbase,hvalue.filter_mono (ae_mono (domainMeasure_le hz))] with x hx hb
    simpa only [hx,sub_zero] using hb
  obtain ⟨d,hd⟩ := hDecay (ball z R) a haNorm haEll g v heqv (M*Real.sqrt (n : ℝ))
    (mul_nonneg hM (Real.sqrt_nonneg _)) hgv z R hR (Subset.refl _) 0 1 zero_lt_one hvBound j
  have hsmallR : ball z ((1/4 : ℝ)^j*R) ⊆ ball z R :=
    ball_subset_ball (mul_le_of_le_one_left hR.le (pow_le_one₀ (by norm_num) (by norm_num)))
  refine ⟨d,?_⟩
  filter_upwards [hd,hbase.filter_mono (ae_mono (domainMeasure_le hsmallR))] with x hx hrep
  rwa [hrep] at hx


end WeightedCalderon.CriticalRegularity
