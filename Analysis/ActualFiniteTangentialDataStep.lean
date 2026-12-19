module
public import ActualFiniteTangentialData
/-! Actual one-step propagation of the finite tangential induction data.
All native differentiated loads, classical values, lower top-jet Holder
bounds and native readings are derived from the old genuine weak law.
No new state/load regularity or differentiated PDE certificate is assumed.
Codex AI; the attributed native commutator, classical uniqueness and
finite Holder calculus are reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open scoped Sobolev ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem finite_family_lower_holder
    {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r : ℕ) (K : Set E) (hK : IsCompact K) (hConv : Convex ℝ K)
    (f : I→E→F) (hf : ∀ i,ContDiff ℝ (r+1) (f i))
    (a : NNReal) (ha : a≤1) :
    ∃ C : NNReal,∀ i,HolderOnWith C a (iteratedFDeriv ℝ r (f i)) K := by
  classical
  have hEach (i : I) : ∃ C : NNReal,
      HolderOnWith C a (iteratedFDeriv ℝ r (f i)) K := by
    obtain ⟨M,C,hM,hC⟩ := exists_actual_Ck_succ_compact_convex_jet_holder_budgets
      r K hK hConv (f i) (hf i) a ha
    exact ⟨C,hC r le_rfl⟩
  choose C hC using hEach
  exact ⟨∑ i,C i,fun i => (hC i).mono_const
    (Finset.single_le_sum (fun j _ => (show (0 : NNReal)≤C j from zero_le))
      (Finset.mem_univ i))⟩

theorem exists_actual_finite_tangential_data_step
    {n r : ℕ} [Fact (0<n)]
    {O K : Set (ℝ^n)} {a : NNReal}
    (hO : IsOpen O) (hK : IsCompact K) (hConv : Convex ℝ K) (ha : a≤1)
    (d : ActualFiniteTangentialData n (r+1) O K a)
    (k : Fin n) (hk : k≠PDE.Common.lastIndex (n := n)) :
    ∃ e : ActualFiniteTangentialData n r O K a,
      e.A=(fun i j => lowerOrderCLM (by omega : r+1≤r+2) (d.A i j)) ∧
      e.U=derivativeWordCLM (n := n) (m := r+3) (r := r+2) (p := 2)
        (Ω := HalfSpace.upper n) [k] (by simp;omega) d.U ∧
      e.coeff=d.coeff ∧
      e.value=PDE.partialDeriv k d.value ∧
      (∀ i,e.load i=fun x => PDE.partialDeriv k (d.load i) x-
        ∑ j,PDE.partialDeriv k (d.coeff i j) x*PDE.partialDeriv j d.value x-
          (if i=k then d.scalar x else 0)) ∧
      e.f=0 ∧ e.scalar=(fun _ => 0) := by
  classical
  let B := HalfSpace.upper n∩O
  have hB : IsOpen B := (HalfSpace.isOpen_upper (n := n)).inter hO
  let Da := fun i j => PDE.partialDeriv k (d.coeff i j)
  let Df := fun i => PDE.partialDeriv k (d.load i)
  let G := fun j => PDE.partialDeriv j d.value
  obtain ⟨Ca,hDaPair⟩ := exists_actual_finite_family_directional_top_jet_holder
    (r+1) K hK hConv (fun p : Fin n×Fin n => d.coeff p.1 p.2)
      (fun p => d.coeff_smooth p.1 p.2)
      (fun _ => EuclideanSpace.single k (1 : ℝ)) d.Ca a ha
      (fun p => d.coeff_holder p.1 p.2)
  have hDa (i j : Fin n) : ContDiff ℝ (r+1) (Da i j) ∧
      HolderOnWith Ca a (iteratedFDeriv ℝ (r+1) (Da i j)) K := by
    simpa only [Da,PDE.partialDeriv] using! hDaPair (i,j)
  obtain ⟨Cf,hDfRaw⟩ := exists_actual_finite_family_directional_top_jet_holder
    (r+1) K hK hConv d.load d.load_smooth
      (fun _ => EuclideanSpace.single k (1 : ℝ)) d.Cf a ha d.load_holder
  have hDf (i : Fin n) : ContDiff ℝ (r+1) (Df i) ∧
      HolderOnWith Cf a (iteratedFDeriv ℝ (r+1) (Df i)) K := by
    simpa only [Df,PDE.partialDeriv] using! hDfRaw i
  obtain ⟨Cg,hGRaw⟩ := exists_actual_finite_family_directional_top_jet_holder
    (r+1) K hK hConv (fun _ : Fin n => d.value) (fun _ => d.value_smooth)
      (fun j => EuclideanSpace.single j (1 : ℝ)) d.Cu a ha (fun _ => d.value_holder)
  have hG (j : Fin n) : ContDiff ℝ (r+1) (G j) ∧
      HolderOnWith Cg a (iteratedFDeriv ℝ (r+1) (G j)) K := by
    simpa only [G,PDE.partialDeriv] using! hGRaw j
  have hDaAE (i j : Fin n) :
      (wkpCoordinateCLM (firstDerivIndex n (r+2) (by omega) k) (d.A i j) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n B] Da i j :=
    actual_native_first_classical_reading_below_order hB inter_subset_left
      (by omega : 0<r+2) (le_refl (r+2)) (d.A i j) (d.coeff i j)
        (d.coeff_smooth i j) (d.coeff_reading i j) k
  have hDfAE (i : Fin n) :
      (wkpCoordinateCLM (firstDerivIndex n (r+2) (by omega) k) (d.F i) : ℝ^n→ℝ)
        =ᵐ[domainMeasure n B] Df i :=
    actual_native_first_classical_reading_below_order hB inter_subset_left
      (by omega : 0<r+2) (le_refl (r+2)) (d.F i) (d.load i)
        (d.load_smooth i) (d.load_reading i) k
  have hGAE (j : Fin n) :
      (wkpCoordinateCLM (firstDerivIndex n (r+3) (by omega) j) d.U : ℝ^n→ℝ)
        =ᵐ[domainMeasure n B] G j :=
    actual_native_first_classical_reading_below_order hB inter_subset_left
      (by omega : 0<r+2) (by omega : r+2≤r+3) d.U d.value
        d.value_smooth d.value_reading j
  obtain ⟨hT,S,Cs,hSClass,hSRead,hEq⟩ :=
    exists_actual_higher_scalar_commutator_classical_holder_reading
      (by omega : 0<r+1) d.A d.F d.U d.f d.trace d.weak k hk
      O K hO hK hConv Da Df G d.scalar
      (fun i j => (hDa i j).1) (fun i => (hDf i).1)
      (fun j => (hG j).1) d.scalar_smooth Ca Cf Cg d.Cq a ha
      (fun i j => (hDa i j).2) (fun i => (hDf i).2)
      (fun j => (hG j).2) d.scalar_holder hDaAE hDfAE hGAE d.scalar_reading
  let T := derivativeWordCLM (n := n) (m := r+3) (r := r+2) (p := 2)
    (Ω := HalfSpace.upper n) [k] (by simp;omega) d.U
  let Anew := fun i j => lowerOrderCLM (n := n) (k := r+1) (m := r+2) (p := ∞)
    (Ω := HalfSpace.upper n) (by omega) (d.A i j)
  obtain ⟨Cnew,hCoeffNew⟩ := finite_family_lower_holder
    (r+1) K hK hConv (fun p : Fin n×Fin n => d.coeff p.1 p.2)
      (fun p => d.coeff_smooth p.1 p.2) a ha
  have hTB : wkpBaseCoordinateCLM T=
      wkpCoordinateCLM (firstDerivIndex n (r+3) (by omega) k) d.U := by
    simp only [T,wkpBaseCoordinateCLM_apply,wkpCoordinateCLM_apply,
      derivativeWordCLM_apply,derivativeWordIndex_singleton_baseIndex]
  let e : ActualFiniteTangentialData n r O K a := {
    A := Anew
    F := S
    f := 0
    U := T
    trace := hT
    weak := by
      intro V
      simpa only [map_zero,inner_zero_left,add_zero,Anew,
        wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
        DerivIndex.castOrder_baseIndex] using! hEq V
    coeff := d.coeff
    load := fun i x => Df i x-∑ j,Da i j x*G j x-(if i=k then d.scalar x else 0)
    value := G k
    scalar := fun _ => 0
    coeff_smooth := fun i j => (d.coeff_smooth i j).of_le (by norm_cast;omega)
    load_smooth := fun i => (hSClass i).1
    value_smooth := (hG k).1
    scalar_smooth := contDiff_const
    Ca := Cnew
    Cf := Cs
    Cu := Cg
    Cq := 0
    coeff_holder := fun i j => hCoeffNew (i,j)
    load_holder := fun i => (hSClass i).2
    value_holder := (hG k).2
    scalar_holder := by
      have hz : HolderWith (0 : NNReal) a
          (0 : ℝ^n→ContinuousMultilinearMap ℝ (fun _ : Fin r => ℝ^n) ℝ) :=
        HolderWith.zero
      simpa only [iteratedFDeriv_fun_zero] using! hz.holderOnWith (s := K)
    coeff_reading := by
      intro i j
      simpa only [Anew,wkpBaseCoordinateCLM_apply,lowerOrderCLM_apply,
        DerivIndex.castOrder_baseIndex] using! d.coeff_reading i j
    load_reading := by
      intro i
      simpa only [wkpBaseCoordinateCLM_apply,baseIndex_toList,
        PDE.iteratedPartialDeriv,wkpCoordinateCLM_apply] using! hSRead i (baseIndex n (r+1))
    value_reading := by
      rw [hTB]
      exact hGAE k
    scalar_reading := by
      have hz := Lp.coeFn_zero ℝ 2 (domainMeasure n (HalfSpace.upper n))
      simpa only [map_zero] using!
        (ae_restrict_of_ae_restrict_of_subset
          (show HalfSpace.upper n∩O⊆HalfSpace.upper n from inter_subset_left) hz)
  }
  exact ⟨e,rfl,rfl,rfl,rfl,fun _ => rfl,rfl,rfl⟩

end WeightedCalderon.CriticalRegularity
