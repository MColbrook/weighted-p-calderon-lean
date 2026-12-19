module

public import NativeSourceComponentCoercivity
public import FirstLogNativeComponentNormalizedBulk
public import FirstLogCappedChartRelativeTensor

/-! First-log uniform adaptation (Codex AI) of the attributed
actual source-native active component budgets before every cap/state.
A genuine positive native component level and the compact inverse chart
derive the physical annulus; actual source tensor representatives supply
coercivity and entry bounds. The literal spatial-load rows have their
uniform constitutive-scale budget from the actual position derivative.
The same constants precede every component, amplitude, cap and source
state. Only the displayed local physical amplitude remains an iteration
input; no annulus, matrix/load bound or PDE estimate is supplied.
Reuse: attributed accepted chart relative tensors, raw source rows and
normalized position bounds by Codex AI, Mathlib
finite-coordinate CLM identities and pinned PDEAtlas actual weak graphs.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option backward.isDefEq.respectTransparency false

theorem exists_first_log_uniform_native_component_active_band_bounds {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1)))
      (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ 2 (fun x => E x)) (hEi : ContDiff ℝ 2 (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (J0 J1 : ℝ) (hJ1 : 0≤J1) (p B0 a : ℝ) (hp : 1 < p) (ha : 0 < a) :
    ∃ α Λ M : ℝ,0 < α ∧ 0 ≤ Λ ∧ 0 < M ∧
      ∀ (b : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hb : ContDiff ℝ ∞ b),
      HasCompactSupport b →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x∈K →
        |b (E.symm x)|≤J0 ∧ ‖gradient b (E.symm x)‖≤J1) →
      ∀ μ ε L : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      ∀ (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
        (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1))) (CJ : ℝ≥0)
        (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      ∀ l : Fin (m+1),∀ O : Set (EuclideanSpace ℝ (Fin (m+1))),O ⊆ K →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩;
      let P := nativeH1GradientField D (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      let N := partialDerivCLM l (W+H);
      let σ : ℝ := (ε+μ^2)^((p-2)/2);
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ O →
        a*μ < wkpBaseCoordinateCLM N x →
        (∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,ξ i*ξ i) ≤ ∑ i,∑ j,A i j x*ξ j*ξ i) ∧
        (∀ i j,‖A i j x‖ ≤ Λ*σ) ∧ (∀ i,‖GQ i l x‖ ≤ M*σ*μ) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨B0inv,hB0inv,hRange⟩ := exists_actual_compact_chart_gradient_range E
    (hE.of_le (by norm_num)) (hEi.of_le (by norm_num)) K hK hKt
  let t : ℝ := min 1 (a/B0inv)
  have ht : 0 < t := lt_min zero_lt_one (div_pos ha hB0inv)
  have ht1 : t ≤ 1 := min_le_left _ _
  obtain ⟨α,Λ,hα,hΛ,hTensor⟩ := exists_first_log_uniform_capped_chart_relative_tensor_bounds E
    (hE.of_le (by norm_num)) (hEi.of_le (by norm_num)) K hK hKt J0 p t B0 hp ht ht1
  obtain ⟨M,hM,hBulk⟩ := exists_first_log_uniform_native_component_normalized_bulk_bounds
    E hE hEi K hK hKt J0 J1 hJ1 p B0 hp
  refine ⟨α,Λ,M,hα,hΛ,hM,?_⟩
  intro b hb hbc hlog μ ε L hμ hμB hε hL θ W H J CJ Q S A B GQ GS hsys l O hOK D P hupper N σ
  have hBulk0 := hBulk b hb μ ε L hμ hμB hε hL θ W H J CJ Q S A B GQ GS hsys hlog l O hOK hupper
  have hpv := VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin (m+1) => (partialDerivCLM i (W+H) : WkpSpaceOn (m+1) 1 2 D))
    (baseIndex (m+1) 1)
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,_hrows,_hglobal,htrue,_hLaw⟩ := hsys
  filter_upwards [hpv,htrue,hupper,hBulk0,hlog] with x hpx htx hu hbulk hlogx hx hactive
  have hpc : P.val (baseIndex (m+1) 1) x l=wkpBaseCoordinateCLM N x := by
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (m+1)) => v l) hpx
    simpa only [P,N,nativeH1GradientField,PiLp.toLp_apply,wkpBaseCoordinateCLM_apply] using! hh
  have hcoord : a*μ ≤ ‖P.val (baseIndex (m+1) 1) x‖ := by
    have hn := PiLp.norm_apply_le (P.val (baseIndex (m+1) 1) x) l
    rw [hpc,Real.norm_eq_abs] at hn
    exact hactive.le.trans ((le_abs_self _).trans hn)
  have hlower : t*μ ≤ ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ := by
    have hh := hcoord.trans (hRange x (hOK hx) (P.val (baseIndex (m+1) 1) x))
    calc
      _ ≤ (a/B0inv)*μ := mul_le_mul_of_nonneg_right (min_le_right _ _) hμ.le
      _ = (a*μ)/B0inv := by ring
      _ ≤ _ := (div_le_iff₀ hB0inv).mpr (by nlinarith only [hh])
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨hAt,hAp⟩ := hTensor b μ ε L hμ hμB hε hL x (hOK hx) (hlogx (hOK hx)).1
    (P.val (baseIndex (m+1) 1) x) hlower (hu hx)
  obtain ⟨hAell,hAentry⟩ := coordinate_bounds_of_relative_tensor _ α Λ σ hσ hAt hAp
  obtain ⟨_hq,_hs,hArep,_hb,_hgq,_hgs⟩ := htx (hOK hx)
  refine ⟨?_,?_,?_⟩
  · intro ξ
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
      rw [hArep]
      ring
    simpa only [dotProduct] using hh.trans_eq heq
  · intro i j
    rw [hArep,Real.norm_eq_abs]
    exact hAentry i j
  · intro i
    simpa only [Real.norm_eq_abs] using (hbulk hx i).2

end WeightedCalderon.CriticalRegularity
