module
public import ActualNativeHhLiteralConjugatedCorrection
public import L2ConjugationTransfer
public import FamilyTestAdjoint
/-! A literal local fixed point gives the ORIGINAL adjoint equation
on the smaller room. Only the actual R_h distribution law, genuine
full-graph restriction, and literal AE multiplier readouts are used.
No differentiation of an L2 representative or PDE certificate.
Codex AI; accepted L2 conjugation reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.Nonlinear
open Set MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.WeakProblem WeightedCalderon.Profile
open WeightedCalderon.CompactTest WeightedCalderon.Friedrichs
open scoped ENNReal Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_local_adjoint_equation_of_literal_fixed_point
    {n k : ℕ} (O V : TopologicalSpace.Opens (Space n))
    (hVO : (V : Set (Space n)) ⊆ (O : Set (Space n)))
    (hOc : IsCompact (closure (O : Set (Space n))))
    (h : ℝ) [Fact (0<h)]
    (Psi : Space n→ℝ) (hPsi : ContDiff ℝ ∞ Psi)
    (eta0 : NativeTest n) (hOne : ∀ x∈V,eta0.toFun x=1)
    (W : UniformEllipticFamily n) (s : SmallParameter W.radius)
    (R : LocalL2 O →L[ℝ] LocalL2 O)
    (hR : ∀ (f : LocalL2 O) (phi : SmoothTest O),
      (∫ x,R f x*exponentialConjugation Psi hPsi (familyTestAdjoint W s) phi x
        ∂volume.restrict (O : Set (Space n)))=
        ∫ x,f x*phi x ∂volume.restrict (O : Set (Space n)))
    (Q : ActualLocalScaledSobolev (m:=k) (O : Set (Space n)) h →L[ℝ]
      ActualLocalScaledSobolev (m:=k+2) (V : Set (Space n)) h)
    (hQ : ∀ F : ActualLocalScaledSobolev (m:=k) (O : Set (Space n)) h,
      wkpBaseCoordinateCLM (show WkpSpaceOn n (k+2) 2 V from Q F)=
        restrictDerivLp hVO (R (wkpBaseCoordinateCLM
          (show WkpSpaceOn n k 2 O from F))))
    (E : WkpSpaceOn n (k+2) 2 V →L[ℝ] WkpSpaceOn n (k+2) 2 O)
    (M : WkpSpaceOn n (k+2) 2 O →L[ℝ] WkpSpaceOn n (k+2) 2 O)
    (S : WkpSpaceOn n k 2 O →L[ℝ] WkpSpaceOn n k 2 O)
    (hE : ∀ F,restrictCLM V.isOpen.measurableSet hVO (E F)=F)
    (hM : ∀ F,baseRepresentative (M F)=ᵐ[SobolevSpace.domainMeasure n O]
      (fun x => Real.exp (-Psi x)*baseRepresentative F x))
    (hS : ∀ F,baseRepresentative (S F)=ᵐ[SobolevSpace.domainMeasure n O]
      (fun x => eta0.toFun x*Real.exp (Psi x)*baseRepresentative F x))
    (N : WkpSpaceOn n (k+2) 2 O → WkpSpaceOn n k 2 O)
    (F : WkpSpaceOn n k 2 O) (z : WkpSpaceOn n (k+2) 2 V)
    (hFix : z=-(show WkpSpaceOn n (k+2) 2 V from
      Q (show ActualLocalScaledSobolev (m:=k) (O : Set (Space n)) h
        from S (F+N (M (E z))))))
    (r : Space n→ℝ)
    (hRep : r=ᵐ[SobolevSpace.domainMeasure n O] baseRepresentative (M (E z))) :
    ∀ phi : SmoothTest V,
      functionPairing r (familyTestAdjoint W s phi)=
        -functionPairing (baseRepresentative (F+N (M (E z)))) phi := by
  let T := F+N (M (E z))
  let Y : LocalL2 O := R (wkpBaseCoordinateCLM (S T))
  obtain ⟨xi,_hxi,hxiOne,_⟩ :=
    TestFunction.exists_eq_one_on_compact isOpen_univ hOc (subset_univ _)
  let pm : NativeTest n := multiplier (fun x => Real.exp (-Psi x)) hPsi.neg.exp xi
  have hpm (x : Space n) (hx : x∈O) : pm.toFun x=Real.exp (-Psi x) := by
    change (Real.exp (-Psi x)*xi.toFun x)=_
    rw [hxiOne x (subset_closure hx),mul_one]
  let Ym := localTestMultiplier pm Y
  let Tm := localTestMultiplier pm (wkpBaseCoordinateCLM (S T))
  have hOriginal := original_adjoint_equation_of_conjugated_L2
    Psi hPsi pm hpm (familyTestAdjoint W s) Y (wkpBaseCoordinateCLM (S T))
      (hR (wkpBaseCoordinateCLM (S T)))
  have hz0 := congrArg wkpBaseCoordinateCLM hFix
  have hz1 : wkpBaseCoordinateCLM z=
      -wkpBaseCoordinateCLM (show WkpSpaceOn n (k+2) 2 V from
        Q (show ActualLocalScaledSobolev (m:=k) (O : Set (Space n)) h from S T)) := by
    simpa only [map_neg,T] using hz0
  have hzB : wkpBaseCoordinateCLM z= -restrictDerivLp hVO Y :=
    hz1.trans (congrArg Neg.neg
      (hQ (show ActualLocalScaledSobolev (m:=k) (O : Set (Space n)) h from S T)))
  have hzAE : baseRepresentative z=ᵐ[SobolevSpace.domainMeasure n V] (fun x => -Y x) := by
    filter_upwards [Lp.coeFn_neg (restrictDerivLp hVO Y),
      restrictDerivLp_apply_ae hVO Y] with x hn hr
    change wkpBaseCoordinateCLM z x= -Y x
    rw [hzB,hn]
    change -(restrictDerivLp hVO Y x)= -Y x
    rw [hr]
  have hEzAE : baseRepresentative (E z)=ᵐ[SobolevSpace.domainMeasure n V]
      baseRepresentative z := by
    have ha := restrictDerivLp_apply_ae hVO (wkpBaseCoordinateCLM (E z))
    have heq := congrArg wkpBaseCoordinateCLM (hE z)
    change restrictDerivLp hVO (wkpBaseCoordinateCLM (E z))=wkpBaseCoordinateCLM z at heq
    rw [heq] at ha
    exact ha.symm
  have hRepV := hRep.filter_mono (ae_mono (Measure.restrict_mono hVO le_rfl))
  have hMV := (hM (E z)).filter_mono (ae_mono (Measure.restrict_mono hVO le_rfl))
  have hYmV := (localTestMultiplier_ae pm Y).filter_mono
    (ae_mono (Measure.restrict_mono hVO le_rfl))
  have hrY : r=ᵐ[SobolevSpace.domainMeasure n V] (fun x => -Ym x) := by
    filter_upwards [hRepV,hMV,hEzAE,hzAE,hYmV,
      ae_restrict_mem V.isOpen.measurableSet] with x hr hm he hz hym hx
    change r x= -Ym x
    rw [hr,hm,he,hz]
    change Real.exp (-Psi x)*(-Y x)= -Ym x
    rw [hym,hpm x (hVO hx)]
    ring
  have hPair (g : Space n→ℝ) (phi : SmoothTest V) :
      (∫ x,g x*phi x ∂volume.restrict (O : Set (Space n)))=functionPairing g phi := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : phi x=0 := image_eq_zero_of_notMem_tsupport
      (fun ht => hx (hVO (phi.tsupport_subset ht)))
    rw [hz,mul_zero]
  intro phi
  let phiO : SmoothTest O :=
    ⟨(phi : Space n→ℝ),phi.contDiff,phi.hasCompactSupport,
      fun x hx => hVO (phi.tsupport_subset hx)⟩
  let incl : SmoothTest V →ₗ[ℝ] SmoothTest O :=
    { toFun := fun psi => ⟨(psi : Space n→ℝ),psi.contDiff,psi.hasCompactSupport,
        fun x hx => hVO (psi.tsupport_subset hx)⟩
      map_add' := by intro a b; ext x; rfl
      map_smul' := by intro a b; ext x; rfl }
  have hDer (i : Fin n) (psi : SmoothTest V) :
      incl (coordinateTestDerivative i psi)=coordinateTestDerivative i (incl psi) := by
    ext x
    rfl
  have hMul (a : Space n→ℝ) (ha : ContDiff ℝ ∞ a) (psi : SmoothTest V) :
      incl (multiplier a ha psi)=multiplier a ha (incl psi) := by
    ext x
    rfl
  have hAdj : incl (familyTestAdjoint W s phi)=familyTestAdjoint W s (incl phi) := by
    simp only [familyTestAdjoint,fullCoefficientTestAdjoint,LinearMap.add_apply,
      LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,LinearMap.comp_apply,
      map_add,map_sub,map_smul,map_sum,hDer,hMul]
  have hP (x : Space n) : familyTestAdjoint W s phiO x=familyTestAdjoint W s phi x :=
    (congrArg (fun psi : SmoothTest O => psi x) hAdj).symm
  have hrImp : ∀ᵐ x ∂volume,x∈V → r x= -Ym x :=
    (ae_restrict_iff' V.isOpen.measurableSet).mp hrY
  have hrImpO : ∀ᵐ x ∂volume.restrict (O : Set (Space n)),x∈V → r x= -Ym x :=
    ae_restrict_of_ae hrImp
  have hLeft : functionPairing r (familyTestAdjoint W s phi)=
      -(∫ x,Ym x*familyTestAdjoint W s phiO x
        ∂volume.restrict (O : Set (Space n))) := by
    rw [←hPair r (familyTestAdjoint W s phi),←integral_neg]
    apply integral_congr_ae
    filter_upwards [hrImpO] with x hx
    rw [hP]
    by_cases hV : x∈V
    · rw [hx hV]
      ring
    · have hz : familyTestAdjoint W s phi x=0 :=
        image_eq_zero_of_notMem_tsupport
          (fun ht => hV ((familyTestAdjoint W s phi).tsupport_subset ht))
      rw [hz]
      ring
  have hRight : (∫ x,Tm x*phiO x ∂volume.restrict (O : Set (Space n)))=
      functionPairing (baseRepresentative T) phi := by
    rw [←hPair (baseRepresentative T) phi]
    apply integral_congr_ae
    filter_upwards [localTestMultiplier_ae pm (wkpBaseCoordinateCLM (S T)),
      hS T,ae_restrict_mem O.isOpen.measurableSet] with x hm hs hx
    change Tm x*phi x=baseRepresentative T x*phi x
    by_cases hV : x∈V
    · change (localTestMultiplier pm (wkpBaseCoordinateCLM (S T))) x*phi x=_
      rw [hm,hpm x hx]
      change Real.exp (-Psi x)*baseRepresentative (S T) x*phi x=baseRepresentative T x*phi x
      rw [hs,hOne x hV,one_mul,←mul_assoc,←Real.exp_add]
      simp
    · have hz : phi x=0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hV (phi.tsupport_subset ht))
      simp only [hz,mul_zero]
  calc
    _ = _ := hLeft
    _ = -(∫ x,Tm x*phiO x ∂volume.restrict (O : Set (Space n))) :=
      congrArg Neg.neg (hOriginal phiO)
    _ = _ := congrArg Neg.neg hRight

end WeightedCalderon.Nonlinear
end
