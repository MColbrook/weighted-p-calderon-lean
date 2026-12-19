module

public import ChartPositiveStripAnnulus
public import CappedChartNormalStructure
public import NativeSmoothTangentDatum
public import SourceFullNormalRows

/-! Actual source-native coercivity on the genuine positive normal strip.
The compact inverse-chart budget and explicit source datum/cotangent
budgets DERIVE both physical annuli. The actual source Piola/state tensor
identities then DERIVE the normal-skew coercivity with ONE alpha before
every original cap, amplitude and state. No annulus, derivative-row or
ellipticity estimate certificate is supplied. The remaining explicit
geometry and actual physical upper-gradient bound are true source inputs
to be realized on the final finite windows.
Codex AI; attributed actual compact inverse geometry,
all-p rational capped tensor and native source representative proofs.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity PDE.Analysis
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff Distributions InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_native_positive_strip_coercivity {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hK : IsCompact K) (hKt : K ⊆ E.target)
    (b f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hf : ContDiff ℝ ∞ f)
    (p B0 a c Cg D0 : ℝ) (hp : 1 < p)
    (ha : 0 < a) (hc : 0 < c) (hCg : 0 < Cg) (hD0 : 0 < D0) :
    ∃ α : ℝ,0 < α ∧
      ∀ μ ε L δ : ℝ,0 < μ → μ ≤ B0 → 0 < ε → 1 ≤ L →
      0 ≤ δ → δ ≤ a*c/2 →
      ∀ (A0 : EuclideanSpace ℝ (Fin (m+1)) →L[ℝ] EuclideanSpace ℝ (Fin (m+1))),
      c ≤ ‖A0 (EuclideanSpace.single (Fin.last m) 1)‖ →
      ∀ lo k : ℝ,a*μ ≤ lo → lo ≤ k → k ≤ D0*μ →
      ∀ (θ η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
        (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1))),
      ((wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
        EuclideanSpace ℝ (Fin (m+1)) → ℝ)
          =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f) →
      ∀ (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) →
          EuclideanSpace ℝ (Fin (m+1)))
        (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
        (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
        (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1))),
      NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS →
      let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
        ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
      let r := smoothTangentDatumField f (Fin.last m)
      let P := nativeH1GradientField D (W+H)
      let N := partialDerivCLM (Fin.last m) (W+H);
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        x ∈ K ∧ ‖chartGradientMap E x‖ ≤ Cg ∧
        ‖r x‖ ≤ δ*μ/(2*Cg) ∧ ‖chartGradientMap E x-A0‖ ≤ δ/(2*D0) ∧
        ‖chartGradientMap E x (r x+lo • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ ∧
        ‖chartGradientMap E x (r x+k • EuclideanSpace.single (Fin.last m) 1)‖ ≤ μ) →
      (∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        ‖chartGradientMap E x (P.val (baseIndex (m+1) 1) x)‖ ≤ μ) →
      let σ : ℝ := (ε+μ^2)^((p-2)/2);
      ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),η.toFun x ≠ 0 →
        lo ≤ wkpBaseCoordinateCLM N x ∧ wkpBaseCoordinateCLM N x < k →
        ∀ ξ : Fin (m+1) → ℝ,(α*σ)*(∑ i,(ξ i)^2) ≤
          ∑ i,∑ j,nativeNormalSkewCoefficient A B (Fin.last m) i j x*ξ j*ξ i := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  obtain ⟨t,ht,ht1,hAnn⟩ := exists_actual_chart_positive_strip_annulus
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt a c Cg D0 ha hc hCg hD0
  obtain ⟨α,Λ,C,hα,_hΛ,_hC,hstruct⟩ := exists_actual_capped_chart_relative_normal_structure
    E (hE.of_le (by simp)) (hEi.of_le (by simp)) K hK hKt b hb hbc p t B0 hp ht ht1
  refine ⟨α,hα,?_⟩
  intro μ ε L δ hμ hμB hε hL hδ hδsmall A0 hnormal lo k hlo hlok hk
    θ η W H hH J CJ Q S A B GQ GS hsys D r P N hgeo hupper σ
  let R := nativeH1NormalReferenceField D W H (Fin.last m)
  have href := native_smooth_full_normal_reference_base_ae D f hf W H hH (Fin.last m)
  have hp := VectorValued.ofComponentsCLM_coordinate_ae
    (fun i : Fin (m+1) => (partialDerivCLM i (W+H) : WkpSpaceOn (m+1) 1 2 D))
    (baseIndex (m+1) 1)
  have hskew := ae_all_iff.mpr (fun i : Fin (m+1) => ae_all_iff.mpr
    (fun j : Fin (m+1) => nativeNormalSkewCoefficient_apply_ae A B (Fin.last m) i j))
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,_hrows,_hglobal,htrue,_hLaw⟩ := hsys
  filter_upwards [hp,href,hskew,htrue,hgeo,hupper] with x hpx hrx hcx htx hg hu
  intro hηx hstrip
  rcases hg hηx with ⟨hx,hM,hr,hdiff,hqlo,hqk⟩
  have hpc : P.val (baseIndex (m+1) 1) x (Fin.last m)=wkpBaseCoordinateCLM N x := by
    have hh := congrArg (fun v : EuclideanSpace ℝ (Fin (m+1)) => v (Fin.last m)) hpx
    simpa only [P,N,nativeH1GradientField,PiLp.toLp_apply,wkpBaseCoordinateCLM_apply] using! hh
  have hband := hAnn μ δ lo k hμ hδ hδsmall A0 (Fin.last m) x hx hnormal hM
    (r x) (P.val (baseIndex (m+1) 1) x) hr hdiff hlo hlok hk hqlo hqk
    (by rw [hpc];exact hstrip.1) (by rw [hpc];exact hstrip.2.le) (hu hηx)
  have hRef : R.val (baseIndex (m+1) 1) x=
      r x+wkpBaseCoordinateCLM N x • EuclideanSpace.single (Fin.last m) 1 := hrx
  rw [hpc,← hRef] at hband
  obtain ⟨hql,hqu,hrl,hru⟩ := hband
  obtain ⟨_hq,_hs,ha0,hb0,_hgq,_hgs⟩ := htx hx
  obtain ⟨_hentries,hmore⟩ := hstruct μ ε L hμ hμB hε hL x hx
    (P.val (baseIndex (m+1) 1) x) (R.val (baseIndex (m+1) 1) x) hql hqu hrl hru
  obtain ⟨hco,_hentry,_hgeo⟩ := hmore (Fin.last m)
  let TA := fun i j : Fin (m+1) => (cappedChartStateTensor E p ε L b x
    (P.val (baseIndex (m+1) 1) x) (EuclideanSpace.single j 1)) i
  let TB := fun i j : Fin (m+1) => (cappedChartStateTensor E p ε L b x
    (R.val (baseIndex (m+1) 1) x) (EuclideanSpace.single j 1)) i
  have hcEq : (fun i j => nativeNormalSkewCoefficient A B (Fin.last m) i j x)=
      normalSkewAdjustedMatrix TA (fun i => TB i (Fin.last m)) (Fin.last m) := by
    funext i j
    rw [hcx i j]
    simp only [normalSkewAdjustedMatrix,ha0,hb0,TA,TB]
    rfl
  intro ξ
  have hh := hco ξ
  change (α*σ)*(∑ i,ξ i*ξ i) ≤ principalEnergy
    (normalSkewAdjustedMatrix TA (fun i => TB i (Fin.last m)) (Fin.last m)) ξ at hh
  have heq : principalEnergy
      (normalSkewAdjustedMatrix TA (fun i => TB i (Fin.last m)) (Fin.last m)) ξ=
      ∑ i,∑ j,nativeNormalSkewCoefficient A B (Fin.last m) i j x*ξ j*ξ i := by
    rw [← hcEq]
    unfold principalEnergy
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simpa only [pow_two] using hh.trans_eq heq

end WeightedCalderon.CriticalRegularity
