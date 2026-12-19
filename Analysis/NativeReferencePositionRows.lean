module

public import NativeSmoothTangentDatum
public import CappedReferencePositionRows
public import SourceFullNormalRows
public import NormalStripPositionAlgebra

/-! Actual raw-source identification of EVERY native reference-position row.
True native L2 sums/products identify the actual graph representatives.
Actual smooth datum/weak uniqueness, the literal source B/GS values and
the genuine Frechet split identify these SAME rows with the raw composed
reference derivative. No row, Hessian, primitive, chain or estimate
certificate is assumed. This discharges the position-row bridge needed
by the constructed strip curl and the real normal energy identity.
Codex AI; attributed source/native/target calculus.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open PDE.Elliptic.Regularity.Quasilinear
open scoped ENNReal NNReal Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option backward.isDefEq.respectTransparency false

theorem nativeFullReferencePositionRow_apply_ae {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (B : Fin n → Fin n → DerivLp n ∞ Ω) (H : WkpSpaceOn n 2 2 Ω)
    (GS : Fin n → Fin n → DerivLp n 2 Ω) (k i l : Fin n) :
    (nativeFullReferencePositionRow B H GS k i l : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x =>
        (∑ a,B i a x*nativeTangentDatumRow H k l a x)+GS i l x := by
  let V : DerivLp n 2 Ω := ∑ a,multiplicationCoefficientOperator B i a (nativeTangentDatumRow H k l a)
  filter_upwards [Lp.coeFn_add V (GS i l),
    Lp.coeFn_fun_finsetSum Finset.univ
      (fun a => multiplicationCoefficientOperator B i a (nativeTangentDatumRow H k l a)),
    ae_all_iff.mpr (fun a => multiplicationCoefficientOperator_apply_ae B i a
      (nativeTangentDatumRow H k l a))] with x ha hs hm
  change (V+GS i l) x=_
  change (V+GS i l) x=V x+GS i l x at ha
  rw [ha]
  congr 1
  change V x=(∑ a,B i a x*nativeTangentDatumRow H k l a x)
  rw [hs]
  exact Finset.sum_congr rfl fun a _ => hm a

theorem native_source_reference_position_rows_eq_raw_ae {m : ℕ}
    (E : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin (m+1))) (EuclideanSpace ℝ (Fin (m+1))))
    (hE : ContDiff ℝ ∞ (fun x => E x)) (hEi : ContDiff ℝ ∞ (fun y => E.symm y))
    (p ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (b f : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
    (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)
    (K : Set (EuclideanSpace ℝ (Fin (m+1)))) (hKt : K ⊆ E.target)
    (θ : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
    (W H : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)))
    (hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f)
    (J : EuclideanSpace ℝ (Fin (m+1))×EuclideanSpace ℝ (Fin (m+1)) → EuclideanSpace ℝ (Fin (m+1)))
    (CJ : ℝ≥0) (Q S : Fin (m+1) → WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (A B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (HalfSpace.upper (m+1)))
    (GQ GS : Fin (m+1) → Fin (m+1) → DerivLp (m+1) 2 (HalfSpace.upper (m+1)))
    (hsys : NativeFullNormalSystemOn E p ε L b K θ W H J CJ Q S A B GQ GS) :
    let r := smoothTangentDatumField f (Fin.last m)
    let N := partialDerivCLM (Fin.last m) (W+H);
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),x ∈ K → ∀ i l,
      nativeFullReferencePositionRow B H GS (Fin.last m) i l x=
        (fderiv ℝ (normalReferenceFlux (cappedUnshiftedChartFlux E p ε L b) r (Fin.last m))
          (x,wkpBaseCoordinateCLM N x) (EuclideanSpace.single l 1,0)) i := by
  let D : Opens (EuclideanSpace ℝ (Fin (m+1))) :=
    ⟨HalfSpace.upper (m+1),HalfSpace.isOpen_upper (m+1)⟩
  let r := smoothTangentDatumField f (Fin.last m)
  let N := partialDerivCLM (Fin.last m) (W+H)
  have hr := smoothTangentDatumField_contDiff f hf (Fin.last m)
  obtain ⟨_hJ,_hJc,_hLip,_hJ0,_hrows,_hglobal,htrue,_hLaw⟩ := hsys
  have hpos := ae_all_iff.mpr fun i : Fin (m+1) =>
    ae_all_iff.mpr fun l : Fin (m+1) => nativeFullReferencePositionRow_apply_ae B H GS (Fin.last m) i l
  have hDatum := native_smooth_tangent_datum_rows_ae (HalfSpace.isOpen_upper (m+1)) f hf H hH (Fin.last m)
  have hRef := native_smooth_full_normal_reference_base_ae D f hf W H hH (Fin.last m)
  filter_upwards [htrue,hpos,hDatum,hRef] with x ht hp hd href
  intro hx i l
  rcases ht hx with ⟨_hq,_hs,_ha,hb',_hgq,hgs⟩
  change (nativeH1NormalReferenceField D W H (Fin.last m)).val (baseIndex (m+1) 1) x=
    r x+wkpBaseCoordinateCLM N x • EuclideanSpace.single (Fin.last m) 1 at href
  rw [href] at hb' hgs
  rw [hp i l,actual_capped_reference_position_coordinate_split E hE hEi p ε L hε hL
    b hb r hr (Fin.last m) x (hKt hx) (wkpBaseCoordinateCLM N x) (EuclideanSpace.single l 1) i]
  simp_rw [hb',hgs,hd]
  ring

end WeightedCalderon.CriticalRegularity
