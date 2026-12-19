module
public import GlobalBoundedCappedLimit
/-! The actual scalar compactness argument for ANY genuine bounded capped
Dirichlet family, retaining the supplied common global gradient bound.
The sequence, actual weak PDE/trace/energy and bound are explicit auxiliary
inputs; the final affine-source theorem constructs every one of them.
Codex AI factors the attributed analytic/Root
weak graph compactness and dual-separation proof, with no parent edit. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace WeakProblem CriticalRegularity
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem exists_actual_scalar_limit_of_bounded_capped_family
    {m : ℕ} [Fact (0 < m+1)] (D : SmoothBoundedDomain (m+1)) (hn : 2 ≤ m+1)
    (p : ℝ) (hp : 1<p) (γ : Space (m+1)→ℝ) (hγ : SmoothPositiveWeight D.carrier γ)
    (f : Space (m+1)→ℝ) (hf : ContDiff ℝ ∞ f)
    (G : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (hbase : (wkpBaseCoordinateCLM G : Space (m+1)→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]f)
    (hgrad : (wkpGradientCLM G : Space (m+1)→Space (m+1))=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]gradient f)
    (E0 N : ℝ) (hE0 : 0≤E0) (hN : 0<N)
    (ε L : ℕ→ℝ) (hε : ∀j,0<ε j) (hε1 : ∀j,ε j≤1) (hL : ∀j,1≤L j)
    (hεlim : Tendsto ε atTop (𝓝 0)) (hLlim : Tendsto L atTop atTop)
    (U : ℕ→WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    (htrace : ∀j,U j-G∈wkp0SubmoduleOn (n:=m+1) (k:=1) (p:=2) (Ω:=(D.carrier : Set (Space (m+1)))))
    (hweak : ∀j,∀T:Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      Integrable (nativeCappedFluxPair p γ (ε j) (L j) (U j) T) (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      (∫x,nativeCappedFluxPair p γ (ε j) (L j) (U j) T x ∂SobolevSpace.domainMeasure (m+1) D.carrier)=0)
    (henergy : ∀j,(∫x,nativeCappedRelativeSize p (ε j) (L j) (U j) x ∂SobolevSpace.domainMeasure (m+1) D.carrier)≤E0)
    (hcap : ∀j,∀ᵐx∂SobolevSpace.domainMeasure (m+1) D.carrier,‖wkpGradientCLM (U j) x‖≤N) :
    ∃ (φ : ℕ→ℕ) (Q W : WkpSpaceOn (m+1) 1 (cappedMinimumExponent p) (D.carrier : Set (Space (m+1)))),
      StrictMono φ ∧
      (wkpBaseCoordinateCLM Q : Space (m+1)→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]f ∧
      (wkpGradientCLM Q : Space (m+1)→Space (m+1))=ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]gradient f ∧
      W-Q∈wkp0SubmoduleOn (n:=m+1) (k:=1) (p:=(cappedMinimumExponent p:ENNReal)) (Ω:=(D.carrier:Set (Space (m+1)))) ∧
      MemLp (fun x=>wkpGradientCLM W x) (ENNReal.ofReal p) (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      Integrable (fun x=>‖wkpGradientCLM W x‖^p) (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      (∫x,‖wkpGradientCLM W x‖^p ∂SobolevSpace.domainMeasure (m+1) D.carrier)≤E0 ∧
      (∀ᵐx∂SobolevSpace.domainMeasure (m+1) D.carrier,
        Tendsto (fun j=>wkpGradientCLM (U (φ j)) x) atTop (𝓝 (wkpGradientCLM W x))) ∧
      (∀ᵐx∂SobolevSpace.domainMeasure (m+1) D.carrier,‖wkpGradientCLM W x‖≤N) := by
  letI : IsFiniteMeasure (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) := ⟨by
    simpa only [SobolevSpace.domainMeasure, Measure.restrict_apply_univ] using
      D.bounded.measure_lt_top (μ := volume)⟩
  obtain ⟨b, O, _, _, _, hb, hbc, hKO, hmatch, _, _, _, _⟩ := exists_original_weight_global_log_bounds D γ hγ
  have hγeq : (fun x => Real.exp (b x)) =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] γ := by
    filter_upwards [ae_restrict_mem D.carrier.isOpen.measurableSet] with x hx
    exact hmatch x (hKO (subset_closure hx))
  have hweakb j (T : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1)))) :
      Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T) (SobolevSpace.domainMeasure (m+1) D.carrier) ∧
      (∫ x, nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T x ∂SobolevSpace.domainMeasure (m+1) D.carrier) = 0 := by
    obtain ⟨hi, hz⟩ := hweak j T
    have heq : nativeCappedFluxPair p (fun x => Real.exp (b x)) (ε j) (L j) (U j) T =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
        nativeCappedFluxPair p γ (ε j) (L j) (U j) T := by
      filter_upwards [hγeq] with x hx
      unfold nativeCappedFluxPair
      simp only [hx]
    exact ⟨hi.congr heq.symm, (integral_congr_ae heq).trans hz⟩
  obtain ⟨a, φ, hφ, ha, hmem, hi, hI, halim⟩ := exists_global_capped_gradient_ae_subsequence_with_original_energy
    (by omega : 0 < (m+1)) D.carrier.isOpen D.bounded D.nonempty p hp b hb hbc ε L hε hε1 hL hεlim hLlim
    U hweakb E0 hE0 henergy
  have haN : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,‖a x‖ ≤ N := by
    filter_upwards [halim,ae_all_iff.mpr hcap] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall fun j => hbx (φ j))
  let J : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))) →L[ℝ]
      WkpSpaceOn (m+1) 1 (cappedMinimumExponent p) (D.carrier : Set (Space (m+1))) :=
    lowerExponentOfFiniteMeasureCLM (cappedMinimumExponent_ennreal_le_two p)
  let Q := J G
  let V := fun j => J (U (φ j))
  obtain ⟨B, hB, hnorm⟩ := exists_uniform_capped_minimum_graph_budget
    (by omega : 0 < (m+1)) D.bounded p hp G E0 hE0
  have hVbound j : ‖V j‖ ≤ B :=
    hnorm (ε (φ j)) (hε (φ j)) (hε1 (φ j)) (L (φ j)) (hL (φ j)) (U (φ j)) (htrace (φ j)) (henergy (φ j))
  have hVtrace j : V j - Q ∈ wkp0SubmoduleOn (n := (m+1)) (k := 1)
      (p := (cappedMinimumExponent p : ENNReal)) (Ω := (D.carrier : Set (Space (m+1)))) := by
    have hh := lowerExponent_preserves_native_zeroTrace (cappedMinimumExponent_ennreal_le_two p)
      (⟨U (φ j) - G, htrace (φ j)⟩ : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))))
    simpa only [map_sub] using! hh
  have hq : (1 : ENNReal) < cappedMinimumExponent p := by exact_mod_cast cappedMinimumExponent_gt_one p hp
  obtain ⟨W, F, hF, hWtrace, hWweak⟩ := exists_native_affine_weak_ultrafilter_limit
    hq ENNReal.coe_ne_top Q V hVtrace B hVbound
  have hVgrad j : (wkpGradientCLM (V j) : Space (m+1) → Space (m+1)) =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier]
      fun x => wkpGradientCLM (U (φ j)) x :=
    lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) (U (φ j))
  have hValim : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      Tendsto (fun j => wkpGradientCLM (V j) x) atTop (𝓝 (a x)) := by
    filter_upwards [ae_all_iff.mpr hVgrad, halim] with x hx hlx
    simpa only [hx] using! hlx
  have hWa := native_weak_gradient_eq_ae_limit hq ENNReal.coe_ne_top V W F hF hWweak B hB hVbound a hValim
  have hWmem := MemLp.ae_eq hWa.symm hmem
  have heqI : (fun x => ‖wkpGradientCLM W x‖ ^ p) =ᵐ[SobolevSpace.domainMeasure (m+1) D.carrier] fun x => ‖a x‖ ^ p := by
    filter_upwards [hWa] with x hx
    rw [hx]
  have hWlim : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,
      Tendsto (fun j => wkpGradientCLM (U (φ j)) x) atTop (𝓝 (wkpGradientCLM W x)) := by
    filter_upwards [hWa, halim] with x hx hlx
    simpa only [hx] using! hlx
  have hQbase := (lowerExponentOfFiniteMeasure_apply_ae (cappedMinimumExponent_ennreal_le_two p) G (baseIndex (m+1) 1)).trans hbase
  have hQgrad := (lowerExponent_gradient_ae (cappedMinimumExponent_ennreal_le_two p) G).trans hgrad
  have hWcap : ∀ᵐ x ∂SobolevSpace.domainMeasure (m+1) D.carrier,‖wkpGradientCLM W x‖ ≤ N := by
    filter_upwards [hWa,haN] with x hx hn
    simpa only [hx] using hn
  exact ⟨φ,Q,W,hφ,hQbase,hQgrad,hWtrace,hWmem,
    hi.congr heqI.symm,(integral_congr_ae heqI).trans_le hI,hWlim,hWcap⟩


end WeightedCalderon.Extension
