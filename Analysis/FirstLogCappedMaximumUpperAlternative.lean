module
public import FirstLogCappedMaximumComponentSystem
public import CappedRelativeClippedSymmetry
public import CappedRelativeLevelAgreement
public import InteriorVectorScaleUpperAlternative

/-! The TRUE source weighted capped H1 PDE gives an interior component upper
alternative with constants BEFORE every logarithmic coefficient satisfying ONLY
actual local first-log-jet budgets. H2, vector loads, clipped symmetry, actual
level matching, restriction, affine scaling and the genuine De Giorgi estimate
are derived. The original local amplitude cap remains an explicit hypothesis;
no Hessian-log or desired regularity certificate. All p>1/original sigma.
Codex AI; attributed actual native/constitutive/DG source proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace PDE.Analysis
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_first_log_capped_maximum_component_upper_alternative
    {n : ℕ} [Fact (0 < n)] (p θ B J0 J1 : ℝ)
    (hp : 1 < p) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hB : 0 ≤ B) (hJ1 : 0 ≤ J1)
    {q : ENNReal} (hq2 : 2 < q)
    (hq : q ≤ (if 2 < n then Inequalities.pStar n 2 else 4 : NNReal))
    {m k0 : ℝ} (hm : 0 < m) (hθk : θ < k0) (hk01 : k0 < 1) :
    ∃ R0 τ : ℝ,0 < R0 ∧ R0 ≤ 1 ∧ k0 < τ ∧ τ < 1 ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},
      IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (V : Set (EuclideanSpace ℝ (Fin n)))
        [hV : SobolevSpace.Boundary.C1ExtensionAtlas n V]
        (hVc : IsCompact (closure V)) (hVΩ : closure V ⊆ Ω),
      ∀ (b : EuclideanSpace ℝ (Fin n) → ℝ),ContDiff ℝ ∞ b → HasCompactSupport b →
      (∀ x ∈ V,|b x| ≤ J0) → (∀ x ∈ V,‖gradient b x‖ ≤ J1) →
      ∀ ε L : ℝ,0 < ε → 1 ≤ L →
      ∀ U : WkpSpaceOn n 1 2 Ω,
      (∀ v : H10SpaceOn n Ω,
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v)
          (domainMeasure n Ω) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U v x
          ∂domainMeasure n Ω)=0) →
      (∀ᵐ x ∂domainMeasure n V,‖wkpGradientCLM U x‖ ≤ B) →
      ∃ (W : WkpSpaceOn n 2 2 V)
        (Q : Lp (EuclideanSpace ℝ (Fin n)) ∞ (domainMeasure n V)),
        lowerOrderCLM (by omega : 1 ≤ 2) W =
          restrictCLM hV.isOpen.measurableSet (subset_closure.trans hVΩ) U ∧
        (Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          =ᵐ[domainMeasure n V] wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) ∧
        ‖Q‖ ≤ B ∧
        (∀ᵐ x ∂domainMeasure n V,
          ‖wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x‖ ≤ ‖Q‖) ∧
        ((‖Q‖=0 ∧ (wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) :
            EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
              =ᵐ[domainMeasure n V] (fun _ => 0)) ∨
        (0 < ‖Q‖ ∧
        ∀ s : ℝ,|s| ≤ 1 → ∀ k : Fin n,
        ∀ (z : EuclideanSpace ℝ (Fin n)) (R : ℝ),
          0 < R → R ≤ R0 → ball z (R*2) ⊆ V →
          m*R^n ≤ (volume.restrict (ball z R)).real {x | wkpBaseCoordinateCLM
            ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x ≤ k0} →
          ∀ᵐ x ∂volume.restrict (ball z (R/2)),
            wkpBaseCoordinateCLM ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W) x ≤ τ)) := by
  obtain ⟨α,Λ,M,α0,hα,hΛ,hM,hα0,hSystem⟩ :=
    exists_first_log_capped_maximum_component_system (n := n) p θ B J0 J1 hp hθ hθ1 hB hJ1
  obtain ⟨R0,τ,hR0,hR01,hkτ,hτ1,hUpper⟩ :=
    exists_scale_uniform_actual_vector_upper_alternative (n := n) hq2 hq hα hΛ
      (mul_nonneg hM (Real.sqrt_nonneg _)) hm (hθ.le.trans hθk.le) hk01
  refine ⟨R0,τ,hR0,hR01,hkτ,hτ1,?_⟩
  intro Ω hΩ hΩb V hV hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hWeak hCap
  have hLp : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨W,Q,hW,hQ,hQB,hQcap,hCase⟩ :=
    hSystem hΩ hΩb hVc hVΩ b hb hbc hb0 hb1 ε L hε hL U hWeak hCap
  refine ⟨W,Q,hW,hQ,hQB,hQcap,?_⟩
  rcases hCase with hZero | ⟨hμ,hMax,A,D,F,hA,hD,hDnorm,hDell,hF,hFbound,hEq,hSigned⟩
  · exact Or.inl hZero
  have hSym : AESymmetricCoefficient D :=
    actual_native_relative_clipped_capped_matrix_symmetric
      p ‖Q‖ ε L (θ/Real.sqrt (n : ℝ)) α0 hε hLp (fun x => Real.exp (b x))
      (fun x => wkpGradientCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) x) D hD
  refine Or.inr ⟨hμ,?_⟩
  intro s hs k z R hR hRR0 hz hLower
  obtain ⟨heq,hValue,hLoad,hmatch⟩ := hSigned s hs k
  let u := (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • partialDerivCLM k W
  have hMatch := hmatch k0 hθk.le
  letI : SobolevSpace.Boundary.C1ExtensionAtlas n (ball z (R*2)) :=
    Classical.choice (SobolevSpace.Boundary.nonempty_c1ExtensionAtlas_ball z
      (by positivity : 0 < R*2))
  let v : WkpSpaceOn n 1 2 (ball z (R*2)) :=
    restrictCLM isOpen_ball.measurableSet hz u
  let a (i j : Fin n) := restrictDerivLp hz (A i j)
  let d (i j : Fin n) := restrictDerivLp hz (D i j)
  let g (j : Fin n) := restrictDerivLp hz ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F k j)
  have hd (i j : Fin n) : ‖d i j‖ ≤ Λ :=
    (norm_restrictDerivLp_le hz _).trans (hDnorm i j)
  have hSymd : AESymmetricCoefficient d := by
    intro i j
    filter_upwards [restrictDerivLp_apply_ae hz (D i j),
      restrictDerivLp_apply_ae hz (D j i),
      (hSym i j).filter_mono (ae_mono (domainMeasure_le hz))] with x hx hy hh
    rw [hx,hy,hh]
  have heqv := actual_vector_divergence_equation_restrict
    hV.isOpen isOpen_ball hz A (fun j => (s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F k j) u heq
  have hgv (j : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z (R*2)),‖g j x‖ ≤ M*Real.sqrt (n : ℝ) := by
    filter_upwards [restrictDerivLp_apply_ae hz ((s/nativeMaximumComponentAmplitude (domainMeasure n V) Q) • F k j),
      (hLoad j).filter_mono (ae_mono (domainMeasure_le hz))] with x hx hfx
    exact (congrArg norm hx).trans_le hfx
  have hvUpper : ∀ᵐ x ∂domainMeasure n (ball z (R*2)),wkpBaseCoordinateCLM v x ≤ 1 :=
    native_restricted_upper_bound isOpen_ball.measurableSet hz u 1
      (hValue.mono (fun _ hx => (abs_le.mp hx).2))
  have hvMatch (i j : Fin n) : ∀ᵐ x ∂domainMeasure n (ball z (R*2)),
      k0 < wkpBaseCoordinateCLM v x → a i j x=d i j x := by
    have hh := native_restricted_coefficient_match hz u k0 A D hMatch i j
    filter_upwards [hh,native_shifted_base_ae v k0] with x hx hShift hp
    apply hx
    rw [hShift]
    exact sub_pos.mpr hp
  have hBase : (wkpBaseCoordinateCLM v : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n (ball z (R*2))] wkpBaseCoordinateCLM u :=
    restrictCLM_apply_ae isOpen_ball.measurableSet hz u (baseIndex n 1)
  have hR2 : ball z R ⊆ ball z (R*2) := ball_subset_ball (by linarith only [hR])
  have hvLower : m*R^n ≤ (volume.restrict (ball z R)).real
      {x | wkpBaseCoordinateCLM v x ≤ k0} := by
    have hLevel : {x | wkpBaseCoordinateCLM v x ≤ k0}
        =ᵐ[volume.restrict (ball z R)] {x | wkpBaseCoordinateCLM u x ≤ k0} :=
      (hBase.filter_mono (ae_mono (Measure.restrict_mono hR2 le_rfl))).preimage
        {t : ℝ | t ≤ k0}
    exact hLower.trans_eq (measureReal_congr hLevel).symm
  have hFinal := hUpper z R hR hRR0 a d hd (hDell.restrict hz) hSymd
    g v heqv hgv hvUpper hvLower hvMatch
  have hSmallR : ball z (R/2) ⊆ ball z (R*2) := ball_subset_ball (by linarith only [hR])
  filter_upwards [hFinal,hBase.filter_mono (ae_mono (Measure.restrict_mono hSmallR le_rfl))]
    with x hx hrep
  exact hrep.symm.trans_le hx

end WeightedCalderon.CriticalRegularity
