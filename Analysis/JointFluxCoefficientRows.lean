module

public import SourceJointPiola
public import ChartFluxExtension
public import PDE.Analysis.MeasureTheory.Lp.EssentialSupremum

/-! Actual state-Jacobian coefficients and spatial L2 rows for a joint flux.
A genuine globally C1 Lipschitz joint map and actual measurable/native
inputs construct true L-infinity state coefficients and true L2 spatial
load rows. Their literal representatives and the exact joint weak-chain
decomposition are proved. Position derivatives are retained rather than
being set to zero. Bounds here retain the genuine fixed-map Lipschitz
constant; active-set source-uniform bounds are a later specialization.
Reuse attributed native Lp construction, Mathlib measurable composition
and actual PDEAtlas finite-coordinate continuous-linear reconstruction.
Codex AI.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false

def jointFluxStateEntry {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)) (i j : Fin n) : ℝ :=
  fderiv ℝ J a (0,EuclideanSpace.single j (1 : ℝ)) i

theorem joint_fderiv_coordinate_split {n : ℕ}
    (J : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n))
    (u v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ J a (u,v) i=fderiv ℝ J a (u,0) i+
      ∑ j,jointFluxStateEntry J a i j*v j := by
  have hadd : (u,v)=(u,0)+(0,v) := by simp only [Prod.mk_add_mk,add_zero,zero_add]
  rw [hadd,map_add,PiLp.add_apply]
  congr 1
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (fderiv ℝ J a).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
  simpa only [T,jointFluxStateEntry,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inr_apply,mul_comm] using
    actual_linearMap_coordinate T v i

theorem exists_actual_native_joint_state_coefficients {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (J : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n Ω)) :
    ∃ B : Fin n → Fin n → DerivLp n ∞ Ω,
      (∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => jointFluxStateEntry J (a x) i j) ∧
      ∀ i j,‖B i j‖≤C := by
  have hnorm (z : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
      ‖jointFluxStateEntry J z i j‖≤C := by
    have hc := (PiLp.norm_apply_le (fderiv ℝ J z (0,EuclideanSpace.single j (1 : ℝ))) i).trans
      ((fderiv ℝ J z).le_opNorm (0,EuclideanSpace.single j (1 : ℝ)))
    have hb : ‖((0,EuclideanSpace.single j (1 : ℝ)) :
        EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n))‖=1 := by
      simp only [Prod.norm_def,norm_zero,PiLp.norm_single,norm_one,max_eq_right zero_le_one]
    exact hc.trans (by rw [hb,mul_one];exact norm_fderiv_le_of_lipschitz ℝ hLip)
  have hmem (i j : Fin n) : MemLp (fun x => jointFluxStateEntry J (a x) i j) ∞ (domainMeasure n Ω) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) =>
        jointFluxStateEntry J z i j) := by
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
        ((hJ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    exact memLp_top_of_bound (hcont.comp_aestronglyMeasurable ha) C (.of_forall (fun x => hnorm (a x) i j))
  let B (i j : Fin n) : DerivLp n ∞ Ω := (hmem i j).toLp _
  have hB (i j : Fin n) : (B i j : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => jointFluxStateEntry J (a x) i j := (hmem i j).coeFn_toLp
  refine ⟨B,hB,?_⟩
  intro i j
  exact Lp.norm_top_le_of_ae_bound C.coe_nonneg ((hB i j).mono (fun x hx => by rw [hx];exact hnorm (a x) i j))

theorem exists_actual_native_joint_geometry_rows {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (J : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hJ : ContDiff ℝ 1 J) (C : ℝ≥0) (hLip : LipschitzWith C J)
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n))
    (ha : AEStronglyMeasurable a (domainMeasure n Ω))
    (Y : Fin n → Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω)) :
    ∃ G : Fin n → Fin n → DerivLp n 2 Ω,
      ∀ i k,(G i k : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
        fun x => fderiv ℝ J (a x) (Y k x,0) i := by
  have hmem (i k : Fin n) : MemLp (fun x => fderiv ℝ J (a x) (Y k x,0) i) 2 (domainMeasure n Ω) := by
    have hcont : Continuous (fun z : (EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n))×
        EuclideanSpace ℝ (Fin n) => fderiv ℝ J z.1 (z.2,0) i) := by
      exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
        (((hJ.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply
          (continuous_snd.prodMk continuous_const))
    have hm := hcont.comp_aestronglyMeasurable (ha.prodMk (Lp.memLp (Y k)).aestronglyMeasurable)
    apply ((Lp.memLp (Y k)).norm.const_mul (C : ℝ)).mono' hm
    apply Eventually.of_forall
    intro x
    have hc := (PiLp.norm_apply_le (fderiv ℝ J (a x) (Y k x,0)) i).trans
      ((fderiv ℝ J (a x)).le_opNorm (Y k x,0))
    have hb : ‖((Y k x,0) : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n))‖=‖Y k x‖ := by
      simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    rw [hb] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hLip) (norm_nonneg _))
  exact ⟨fun i k => (hmem i k).toLp _,fun i k => (hmem i k).coeFn_toLp⟩

theorem native_joint_chain_coordinate_row {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (J : EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)×EuclideanSpace ℝ (Fin n))
    (B : Fin n → Fin n → DerivLp n ∞ Ω)
    (hB : ∀ i j,(B i j : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => jointFluxStateEntry J (a x) i j)
    (Y : Lp (EuclideanSpace ℝ (Fin n)) 2 (domainMeasure n Ω))
    (X : Fin n → DerivLp n 2 Ω) (t g : DerivLp n 2 Ω) (i : Fin n)
    (hg : (g : EuclideanSpace ℝ (Fin n) → ℝ)=ᵐ[domainMeasure n Ω]
      fun x => fderiv ℝ J (a x) (Y x,0) i)
    (ht : ∀ᵐ x ∂domainMeasure n Ω,t x=fderiv ℝ J (a x) (Y x,Lp.euclideanTuple X x) i) :
    t=(∑ j,multiplicationCoefficientOperator B i j (X j))+g := by
  let T (j : Fin n) : DerivLp n 2 Ω := multiplicationCoefficientOperator B i j (X j)
  apply Lp.ext
  have hT := ae_all_iff.mpr fun j => multiplicationCoefficientOperator_apply_ae B i j (X j)
  filter_upwards [ht,hg,ae_all_iff.mpr (hB i),hT,Lp.euclideanTuple_apply_ae X,
    Lp.coeFn_fun_finsetSum Finset.univ T,Lp.coeFn_add (∑ j,T j) g]
      with x htx hgx hBx hTx hXx hsum hadd
  change t x=((∑ j,T j)+g) x
  change ((∑ j,T j)+g) x=(∑ j,T j) x+g x at hadd
  rw [hadd,hsum,htx,joint_fderiv_coordinate_split,hgx]
  change fderiv ℝ J (a x) (Y x,0) i+
    ∑ j,jointFluxStateEntry J (a x) i j*(Lp.euclideanTuple X x) j=
      (∑ j,T j x)+fderiv ℝ J (a x) (Y x,0) i
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [hTx j,hBx j,hXx j]

end WeightedCalderon.CriticalRegularity
