module

public import ChartNormalAnnulus
public import CappedChartNormalStructure
public import SourceAllGradientRows

/-! Actual source tensor coercivity on ANY genuine positive component strip.
The compact inverse chart converts a true component level into the physical
annulus. The literal source tensor and true all-p capped relative tensor
then construct one alpha before every cap, amplitude, component and state.
No annulus, ellipticity estimate or derivative certificate is supplied.
Reuse attributed actual compact-chart, relative tensor and native source
representative proofs. Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_native_component_strip_coercivity {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 1 (fun x => E x)) (hEi : ContDiff ℝ 1 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : Continuous b) (hbc : HasCompactSupport b)
    (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a) :
    ∃ α : ℝ,0 < α ∧
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),∀ lo k : ℝ,a*μ ≤ lo →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let P := nativeH1GradientField D (W+H)
      let N := partialDerivCLM l (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      let σ : ℝ := (ε+μ^2)^((p-2)/2);
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k →
        ∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,(ξ i)^2) ≤
          ∑ i,∑ j,A i j x*ξ j*ξ i := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨B0inv,hB0inv,hRange⟩ :=
    exists_actual_compact_chart_gradient_range E hE hEi K hK hKt
  let t : ℝ := min 1 (a/B0inv)
  have ht : 0 < t := lt_min zero_lt_one (div_pos ha hB0inv)
  have ht1 : t ≤ 1 := min_le_left _ _
  obtain ⟨α,Λ,hα,_hΛ,hTensor⟩ := exists_actual_capped_chart_relative_tensor_bounds
    E hE hEi K hK hKt b hb hbc p t B0 hp ht ht1
  refine ⟨α,hα,?_⟩
  intro μ ε L hμ hμB hε hL θ η W H J CJ Q S A B GQ GS hsys l lo k hlo
    D P N hupper σ
  have hpv := VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin (m+1) => (partialDerivCLM i (W+H) : WkpSpaceOn (m+1) 1 2 D))
    (baseIndex (m+1) 1)
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,_hrows,_hglobal,htrue,_hLaw⟩ := hsys
  filter_upwards [hpv,htrue,hupper] with x hpx htx hu
  intro hηx hstrip
  obtain ⟨hx,hxu⟩ := hu hηx
  have hpc : P.val (baseIndex (m+1) 1) x l=wkpBaseCoordinateCLM N x := by
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (m+1)) => v l) hpx
    simpa only [P,N,nativeH1GradientField,PiLp.toLp_apply,wkpBaseCoordinateCLM_apply]
      using! hh
  have hcoord : a*μ ≤ ‖P.val (baseIndex (m+1) 1) x‖ := by
    have hn := PiLp.norm_apply_le (P.val (baseIndex (m+1) 1) x) l
    rw [hpc,Real.norm_eq_abs] at hn
    exact (hlo.trans hstrip.1).trans ((le_abs_self _).trans hn)
  have hlower : t*μ ≤ ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ := by
    have hh := hcoord.trans (hRange x hx (P.val (baseIndex (m+1) 1) x))
    calc
      _ ≤ (a/B0inv)*μ := mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le
      _ = (a*μ)/B0inv := by ring
      _ ≤ _ := (div_le_iff₀ hB0inv).2 (by nlinarith only [hh])
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hAt,hAp⟩ := hTensor μ ε L hμ hμB hε hL x hx
    (P.val (baseIndex (m+1) 1) x) hlower hxu
  obtain ⟨hAell,_hAentry⟩ := coordinate_bounds_of_relative_tensor _ α Λ σ hσ hAt hAp
  obtain ⟨_hq,_hs,ha0,_hb0,_hgq,_hgs⟩ := htx hx
  intro ξ
  have hh := hAell ξ
  have heq : principalEnergy
      (fun i j : Fin (m+1) => (cappedChartStateTensor E p ε L b x
        (P.val (baseIndex (m+1) 1) x) (EuclideanSpace.single j 1)) i) ξ=
      ∑ i,∑ j,A i j x*ξ j*ξ i := by
    unfold principalEnergy
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha0]
    ring
  simpa only [pow_two,dotProduct] using hh.trans_eq heq

end WeightedCalderon.CriticalRegularity
