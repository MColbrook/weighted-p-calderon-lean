module
public import ActualFiniteLinearJetHolder
public import FiniteDirectionalJetHolder
public import FiniteClassicalCommutatorHolder
public import FiniteOrderActualHolderComposition
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-! Literal finite LINEAR tangent-flux row calculus. Actual a/F C(r+1),
old vector G Cr, and REAL tangent scalars theta C(r+1) with their true top
jets DERIVE Cr/top-Holder regularity of
SUM_j[(partial_t aij)Gj+aij(partial_j theta_t)]-partial_t Fi.
No H-field/Hessian/higher row-regularity certificate. Codex AI
Codex AI; attributed Native true directional/product and
reviewed actual finite arithmetic/compact jet calculus reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open Set
open scoped ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)

def actualFiniteLinearFluxTangentRow
    (A : Fin n → Fin n → X → ℝ) (F : Fin n → X → ℝ)
    (G : X → X) (θ : Fin n → X → ℝ) (t i : Fin n) (x : X) : ℝ :=
  (∑ j,((fderiv ℝ (A i j) x (EuclideanSpace.single t 1))*(G x j)+
    A i j x*(fderiv ℝ (θ t) x (EuclideanSpace.single j 1))))-
      fderiv ℝ (F i) x (EuclideanSpace.single t 1)

theorem exists_actual_finite_linear_tangent_flux_rows_holder
    (r : ℕ) (normal : Fin n) (K : Set X) (hK : IsCompact K) (hConv : Convex ℝ K)
    (A : Fin n → Fin n → X → ℝ) (F : Fin n → X → ℝ) (G : X → X)
    (θ : Fin n → X → ℝ)
    (hA : ∀ i j,ContDiff ℝ (r+1) (A i j)) (hF : ∀ i,ContDiff ℝ (r+1) (F i))
    (hG : ContDiff ℝ r G) (hθ : ∀ t,t≠normal → ContDiff ℝ (r+1) (θ t))
    (CA CF CG Cθ a : ℝ≥0) (ha : a≤1)
    (hATop : ∀ i j,HolderOnWith CA a (iteratedFDeriv ℝ (r+1) (A i j)) K)
    (hFTop : ∀ i,HolderOnWith CF a (iteratedFDeriv ℝ (r+1) (F i)) K)
    (hGTop : HolderOnWith CG a (iteratedFDeriv ℝ r G) K)
    (hθTop : ∀ t,t≠normal → HolderOnWith Cθ a (iteratedFDeriv ℝ (r+1) (θ t)) K) :
    ∃ C : ℝ≥0,∀ t,t≠normal → ∀ i,
      ContDiff ℝ r (actualFiniteLinearFluxTangentRow A F G θ t i) ∧
      HolderOnWith C a (iteratedFDeriv ℝ r (actualFiniteLinearFluxTangentRow A F G θ t i)) K := by
  classical
  have hCoord (j : Fin n) : ∃ Cj : ℝ≥0,
      ContDiff ℝ r (fun x => G x j) ∧
      HolderOnWith Cj a (iteratedFDeriv ℝ r (fun x => G x j)) K := by
    let L : X →L[ℝ] ℝ := EuclideanSpace.proj j
    obtain ⟨Cj,hCj⟩ := exists_actual_finite_order_comp_top_jet_holder
      r K hK hConv G L hG L.contDiff CG a ha hGTop
    exact ⟨Cj,L.contDiff.comp hG,hCj⟩
  choose coordCost hCoordC hCoordH using hCoord
  have hForT : ∀ t,∃ Ct : ℝ≥0,t≠normal → ∀ i,
      ContDiff ℝ r (actualFiniteLinearFluxTangentRow A F G θ t i) ∧
      HolderOnWith Ct a (iteratedFDeriv ℝ r (actualFiniteLinearFluxTangentRow A F G θ t i)) K := by
    intro t
    by_cases ht : t=normal
    · exact ⟨0,fun hn => False.elim (hn ht)⟩
    · have hForI (i : Fin n) : ∃ Ci : ℝ≥0,
          ContDiff ℝ r (actualFiniteLinearFluxTangentRow A F G θ t i) ∧
          HolderOnWith Ci a (iteratedFDeriv ℝ r (actualFiniteLinearFluxTangentRow A F G θ t i)) K := by
        let term (j : Fin n) (x : X) :=
          (fderiv ℝ (A i j) x (EuclideanSpace.single t 1))*(G x j)+
            A i j x*(fderiv ℝ (θ t) x (EuclideanSpace.single j 1))
        have hTerm (j : Fin n) : ∃ Cj : ℝ≥0,ContDiff ℝ r (term j) ∧
            HolderOnWith Cj a (iteratedFDeriv ℝ r (term j)) K := by
          obtain ⟨CDa,hDa,hDaTop⟩ := exists_actual_finite_directional_top_jet_holder
            r K hK hConv (A i j) (hA i j) (EuclideanSpace.single t 1) CA a ha (hATop i j)
          obtain ⟨CDθ,hDθ,hDθTop⟩ := exists_actual_finite_directional_top_jet_holder
            r K hK hConv (θ t) (hθ t ht) (EuclideanSpace.single j 1) Cθ a ha (hθTop t ht)
          obtain ⟨MA,CLA,hACap,hALower⟩ :=
            exists_actual_Ck_succ_compact_convex_jet_holder_budgets
              r K hK hConv (A i j) (hA i j) a ha
          have hAr : ContDiff ℝ r (A i j) := (hA i j).of_le (by simp)
          let P1 : X → ℝ := fun x => fderiv ℝ (A i j) x (EuclideanSpace.single t 1)*(G x j)
          let P2 : X → ℝ := fun x => A i j x*fderiv ℝ (θ t) x (EuclideanSpace.single j 1)
          have hP1 : ContDiff ℝ r P1 := hDa.mul (hCoordC j)
          have hP2 : ContDiff ℝ r P2 := hAr.mul hDθ
          obtain ⟨C1,hP1Top⟩ := exists_actual_finite_scalar_product_top_jet_holder
            r K hK hConv (fun x => fderiv ℝ (A i j) x (EuclideanSpace.single t 1))
              (fun x => G x j) hDa (hCoordC j) CDa (coordCost j) a ha hDaTop (hCoordH j)
          obtain ⟨C2,hP2Top⟩ := exists_actual_finite_scalar_product_top_jet_holder
            r K hK hConv (A i j) (fun x => fderiv ℝ (θ t) x (EuclideanSpace.single j 1))
              hAr hDθ CLA CDθ a ha (hALower r le_rfl) hDθTop
          have hNegP2 := actual_holder_iteratedFDeriv_neg r K P2 C2 a hP2Top
          have hAdd : HolderOnWith (C1+C2) a (iteratedFDeriv ℝ r (fun x => P1 x+P2 x)) K := by
            simpa only [sub_neg_eq_add] using
              actual_holder_iteratedFDeriv_sub r K P1 (fun x => -P2 x)
                hP1 hP2.neg C1 C2 a hP1Top hNegP2
          exact ⟨C1+C2,hP1.add hP2,hAdd⟩
        choose termCost hTermC hTermH using hTerm
        have hSumC : ContDiff ℝ r (fun x => ∑ j,term j x) :=
          ContDiff.sum (fun j _ => hTermC j)
        have hSumTop := actual_holder_iteratedFDeriv_finite_sum r K term hTermC termCost a hTermH
        obtain ⟨CDf,hDf,hDfTop⟩ := exists_actual_finite_directional_top_jet_holder
          r K hK hConv (F i) (hF i) (EuclideanSpace.single t 1) CF a ha (hFTop i)
        have hSub := actual_holder_iteratedFDeriv_sub r K
          (fun x => ∑ j,term j x) (fun x => fderiv ℝ (F i) x (EuclideanSpace.single t 1))
            hSumC hDf (∑ j,termCost j) CDf a hSumTop hDfTop
        exact ⟨(∑ j,termCost j)+CDf,hSumC.sub hDf,hSub⟩
      choose rowCost hRowC hRowH using hForI
      let Ct : ℝ≥0 := ∑ i,rowCost i
      refine ⟨Ct,fun _ i => ⟨hRowC i,(hRowH i).mono_const ?_⟩⟩
      exact Finset.single_le_sum (fun j _ => (by positivity : (0 : ℝ≥0)≤rowCost j))
        (Finset.mem_univ i)
  choose tangentCost hTangent using hForT
  let C : ℝ≥0 := ∑ t,tangentCost t
  refine ⟨C,fun t ht i => ⟨(hTangent t ht i).1,((hTangent t ht i).2).mono_const ?_⟩⟩
  exact Finset.single_le_sum (fun j _ => (by positivity : (0 : ℝ≥0)≤tangentCost j))
    (Finset.mem_univ t)

end WeightedCalderon.CriticalRegularity
