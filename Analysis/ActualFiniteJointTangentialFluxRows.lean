module
public import ActualCompactJointScalarFiniteHolderReading
public import ActualFiniteOrderCoordinateJetHolder
public import ActualFiniteScalarGradientHolder
public import FiniteCompactConvexJetHolderBudgets

/-! Genuine finite-order Holder readings of the literal joint tangential
flux rows DB(g(x))(e_j,T(x)). True globally Ck parameter and tangent fields,
with ACTUAL top Holder jets, construct all scalar row fields and constants.
When T is a tangent scalar's gradient, its Ck/top Holder is DERIVED from
the actual C(k+1) scalar/top jet by the Riesz/curry isometry. No unknown
Hessian, desired row derivative, or normal derivative is supplied.
Codex AI; attributed actual finite calculus and
Root's genuine compact joint scalar extension are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

theorem actual_joint_tangential_flux_row_smooth
    (B : X × X → X) (O : Set (X × X)) (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) (j i : Fin n) :
    ContDiffOn ℝ ∞
      (fun q : (X × X) × X => fderiv ℝ B q.1 (EuclideanSpace.single j 1,q.2) i)
      (O ×ˢ (univ : Set X)) := by
  have hDB : ContDiffOn ℝ ∞ (fderiv ℝ B) O :=
    hB.fderiv_of_isOpen hO (by simp)
  have hDBLift : ContDiffOn ℝ ∞ (fun q : (X × X) × X => fderiv ℝ B q.1)
      (O ×ˢ (univ : Set X)) :=
    hDB.comp contDiff_fst.contDiffOn (fun _ hq => hq.1)
  have hDir : ContDiff ℝ ∞
      (fun q : (X × X) × X => (EuclideanSpace.single j (1 : ℝ),q.2)) :=
    contDiff_const.prodMk contDiff_snd
  have hVector := hDBLift.clm_apply hDir.contDiffOn
  have hCoord : ContDiff ℝ ∞ (fun z : X => z i) := contDiff_piLp_apply 2
  intro q hq
  exact hCoord.contDiffAt.comp_contDiffWithinAt q (hVector q hq)

theorem exists_actual_finite_joint_tangential_flux_row_readings
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (g : E → X × X) (T : E → X) (hg : ContDiff ℝ k g) (hT : ContDiff ℝ k T)
    (Cg CT a : ℝ≥0) (ha0 : 0<a) (ha1 : a≤1)
    (hGTop : HolderOnWith Cg a (iteratedFDeriv ℝ k g) K)
    (hTTop : HolderOnWith CT a (iteratedFDeriv ℝ k T) K)
    (B : X × X → X) (O : Set (X × X)) (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) (hRange : MapsTo g K O) (j : Fin n) :
    ∃ (H : Fin n → E → ℝ) (C : ℝ≥0) (V : Set E),
      IsOpen V ∧ K⊆V ∧
      ∀ i,ContDiff ℝ k (H i) ∧ HolderOnWith C a (iteratedFDeriv ℝ k (H i)) K ∧
        EqOn (H i) (fun x => fderiv ℝ B (g x) (EuclideanSpace.single j 1,T x) i) V := by
  classical
  let param := fun x => (g x,T x)
  have hParam : ContDiff ℝ k param := hg.prodMk hT
  have hParamTop := actual_holder_iteratedFDeriv_product k K g T hg hT Cg CT a hGTop hTTop
  have hMaps : MapsTo param K (O ×ˢ (univ : Set X)) :=
    fun x hx => ⟨hRange hx,mem_univ _⟩
  have hEach (i : Fin n) :=
    exists_actual_finite_holder_joint_scalar_reading_on_compact
      k K hK hConv param hParam (Cg+CT) a ha0 ha1 hParamTop
        (fun q : (X × X) × X => fderiv ℝ B q.1 (EuclideanSpace.single j 1,q.2) i)
        (O ×ˢ (univ : Set X)) (hO.prod isOpen_univ)
        (actual_joint_tangential_flux_row_smooth B O hO hB j i) hMaps
  choose H cost U hHC hHH hU hKU hMap hEq using hEach
  let C : ℝ≥0 := ∑ i,cost i
  let V : Set E := ⋂ i,U i
  have hV : IsOpen V := isOpen_iInter_of_finite hU
  have hKV : K⊆V := fun x hx => mem_iInter.mpr (fun i => hKU i hx)
  refine ⟨H,C,V,hV,hKV,?_⟩
  intro i
  have hC : cost i≤C := Finset.single_le_sum (fun j _ => (by positivity : (0 : ℝ≥0)≤cost j))
    (Finset.mem_univ i)
  refine ⟨hHC i,(hHH i).mono_const hC,?_⟩
  intro x hx
  exact hEq i (mem_iInter.mp hx i)

theorem exists_actual_finite_tangent_scalar_flux_row_family
    (k : ℕ) (normal : Fin n) (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K)
    (G : X → X) (hG : ContDiff ℝ k G)
    (θ : Fin n → X → ℝ) (hθ : ∀ j,j≠normal → ContDiff ℝ (k+1) (θ j))
    (CG Cθ a : ℝ≥0) (ha0 : 0<a) (ha1 : a≤1)
    (hGTop : HolderOnWith CG a (iteratedFDeriv ℝ k G) K)
    (hθTop : ∀ j,j≠normal → HolderOnWith Cθ a (iteratedFDeriv ℝ (k+1) (θ j)) K)
    (B : X × X → X) (O : Set (X × X)) (hO : IsOpen O)
    (hB : ContDiffOn ℝ ∞ B O) (hRange : ∀ x∈K,(x,G x)∈O) :
    ∃ (H : Fin n → Fin n → X → ℝ) (C : ℝ≥0),
      ∀ j,j≠normal → ∀ i,ContDiff ℝ k (H j i) ∧
        HolderOnWith C a (iteratedFDeriv ℝ k (H j i)) K ∧
        EqOn (H j i) (fun x => fderiv ℝ B (x,G x)
          (EuclideanSpace.single j 1,gradient (θ j) x) i) K := by
  classical
  have hId : ContDiff ℝ (k+1) (fun x : X => x) := contDiff_id
  obtain ⟨MI,CI,hICap,hITop⟩ :=
    exists_actual_Ck_succ_compact_convex_jet_holder_budgets k K hK hConv
      (fun x : X => x) hId a ha1
  let g : X → X × X := fun x => (x,G x)
  have hg : ContDiff ℝ k g := contDiff_id.prodMk hG
  have hParamTop := actual_holder_iteratedFDeriv_product k K (fun x : X => x) G
    contDiff_id hG CI CG a (hITop k le_rfl) hGTop
  have hEx : ∀ j,∃ (Hj : Fin n → X → ℝ) (Cj : ℝ≥0),
      j≠normal → ∀ i,ContDiff ℝ k (Hj i) ∧
        HolderOnWith Cj a (iteratedFDeriv ℝ k (Hj i)) K ∧
        EqOn (Hj i) (fun x => fderiv ℝ B (x,G x)
          (EuclideanSpace.single j 1,gradient (θ j) x) i) K := by
    intro j
    by_cases hj : j=normal
    · exact ⟨fun _ _ => 0,0,fun hn => False.elim (hn hj)⟩
    · obtain ⟨hGrad,hGradTop⟩ :=
        actual_finite_scalar_gradient_holder k K (θ j) (hθ j hj) Cθ a (hθTop j hj)
      obtain ⟨Hj,Cj,V,hV,hKV,hRead⟩ :=
        exists_actual_finite_joint_tangential_flux_row_readings
          k K hK hConv g (gradient (θ j)) hg hGrad (CI+CG) Cθ a ha0 ha1
            hParamTop hGradTop B O hO hB hRange j
      refine ⟨Hj,Cj,fun _ i => ?_⟩
      exact ⟨(hRead i).1,(hRead i).2.1,(hRead i).2.2.mono hKV⟩
  choose H cost hRows using hEx
  let C : ℝ≥0 := ∑ j,cost j
  refine ⟨H,C,?_⟩
  intro j hj i
  have hC : cost j≤C := Finset.single_le_sum (fun l _ => (by positivity : (0 : ℝ≥0)≤cost l))
    (Finset.mem_univ j)
  exact ⟨(hRows j hj i).1,((hRows j hj i).2.1).mono_const hC,(hRows j hj i).2.2⟩

end WeightedCalderon.CriticalRegularity
