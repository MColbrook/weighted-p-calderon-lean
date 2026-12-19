module
public import Mathlib
@[expose] public noncomputable section
namespace PalomarPaper
open Set Filter MeasureTheory TopologicalSpace Metric
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace Gradient Distributions
open scoped Matrix BigOperators Interval SchwartzMap FourierTransform BoundedContinuousFunction
local notation "g[" f "]"=>_root_.gradient f
local notation "vr[" U "]"=>volume.restrict U
local notation "it[" f "," M "]"=>Integrable f M
local notation "cs[" f "]"=>HasCompactSupport f
local notation "cb[" x "," r "]"=>Metric.closedBall x r
local notation "es[" i "," a "]"=>EuclideanSpace.single i a
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000
local infixr:35 " & "=>And
local notation:50 A:50 " <: " B:51=>A ⊆ B local notation "I[" n "]"=>Fin n local notation "s[" U "]"=>SetLike.coe U
local notation "RR"=>ℝ local notation "NN"=>ℕ local notation "NR"=>ℝ≥0
instance (priority:=20000) numeralAtLeastTwo2:Nat.AtLeastTwo 2:=⟨by decide⟩
abbrev Space (n:NN):=EuclideanSpace RR I[n]
local notation "E[" n "]"=>Space n local notation "S[" n "]"=>Set (Space n) local notation "O[" n "]"=>TopologicalSpace.Opens (Space n) local notation "R[" n "]"=>(Space n → RR) local notation "Z[" n "]"=>(Space n → ℂ) local notation "V[" n "]"=>(Space n → Space n) local notation "K[" n "]"=>(Space n × Space n → RR) local notation "C∞[" f "," U "]"=>ContDiffOn RR ∞ f U local notation "C∞[" f "]"=>ContDiff RR ∞ f
abbrev SmoothTest {n:NN} (Ω:O[n]):=TestFunction Ω RR (⊤:ℕ∞)
local notation "X[" n "]"=>Space (n+1) local notation "r[" n "]"=>(Space (n+1) -> RR) local notation "v[" n "]"=>(Space (n+1) -> Space (n+1)) local notation "k[" n "]"=>(Space (n+1) × Space (n+1) -> RR)
local notation "J[" n "]"=>Fin (n+1)
local notation "T[" U "]"=>SmoothTest U
def domainMeasure {n:NN} (Ω:O[n]):Measure E[n]:=vr[(Ω:S[n])]
local notation "μ[" U "]"=>domainMeasure U
def HasSmoothBoundary {n:NN} (Ω:O[n]):Prop:=∀ x∈frontier (Ω:S[n]),∃ U:O[n],x∈U&∃ ρ:R[n],C∞[ρ,(U:S[n])]&ρ x=0&fderivWithin RR ρ (U:S[n]) x≠0&(U:S[n]) ∩ (Ω:S[n])=(U:S[n]) ∩ {y | ρ y < 0}
structure SmoothBoundedDomain (n:NN) where
  carrier:O[n]
  nonempty:(carrier:S[n]).Nonempty
  bounded:Bornology.IsBounded (carrier:S[n])
  connected:IsConnected (carrier:S[n])
  smoothBoundary:HasSmoothBoundary carrier
local notation "o[" D "]"=>SmoothBoundedDomain.carrier D local notation "Ω[" D "]"=>SetLike.coe (SmoothBoundedDomain.carrier D) local notation "Γ[" D "]"=>frontier (SetLike.coe (SmoothBoundedDomain.carrier D)) local notation "Cl[" D "]"=>closure (SetLike.coe (SmoothBoundedDomain.carrier D)) local notation "bd[" D "]"=>(frontier (SetLike.coe (SmoothBoundedDomain.carrier D)) → RR)
local notation "D[" n "]"=>SmoothBoundedDomain n
local notation "B[" n "]"=>SmoothBoundedDomain (n+1)
def SmoothPositiveWeight {n:NN} (Ω:O[n]) (γ:R[n]):Prop:=(∃ U:O[n],closure (Ω:S[n])<:U&C∞[γ,(U:S[n])])&∀ x∈closure (Ω:S[n]),0 < γ x
local notation "PW[" A "," B "]"=>SmoothPositiveWeight A B
def HasWeakGradient {n:NN} (Ω:O[n]) (u:R[n]) (g:V[n]):Prop:=∀ φ:T[Ω],∀ v:E[n],it[(fun x=>u x * fderiv RR (φ:R[n]) x v),(μ[Ω])]&it[(fun x=>⟪g x,v⟫_RR * φ x),(μ[Ω])]&(∫ x,u x * fderiv RR (φ:R[n]) x v ∂μ[Ω])=-(∫ x,⟪g x,v⟫_RR * φ x ∂μ[Ω])
structure MemW1p {n:NN} (Ω:O[n]) (p:RR)
    (u:R[n]) (g:V[n]):Prop where
  value_memLp:MemLp u (ENNReal.ofReal p) (μ[Ω])
  gradient_memLp:MemLp g (ENNReal.ofReal p) (μ[Ω])
  weakGradient:HasWeakGradient Ω u g
def HasZeroTrace {n:NN} (Ω:O[n]) (p:RR) (u:R[n]) (g:V[n]):Prop:=∃ φ:NN->T[Ω],Tendsto (fun k=>eLpNorm (fun x=>φ k x - u x) (ENNReal.ofReal p) (μ[Ω])) atTop (𝓝 0)&Tendsto (fun k=>eLpNorm (fun x=>∇ (φ k:R[n]) x - g x) (ENNReal.ofReal p) (μ[Ω])) atTop (𝓝 0)
def SameTrace {n:NN} (Ω:O[n]) (p:RR) (u v:R[n]) (g h:V[n]):Prop:=HasZeroTrace Ω p (fun x=>u x - v x) (fun x=>g x - h x)
local notation "ST[" A "," B "," C "," D "," E "," F "]"=>SameTrace A B C D E F
def fluxPairDensity {n:NN} (p:RR) (γ:R[n]) (g h:V[n]) (x:E[n]):RR:=γ x * ‖g x‖ ^ (p - 2) * ⟪g x,h x⟫_RR
def IsWeakSolution {n:NN} (Ω:O[n]) (p:RR) (γ u:R[n]) (g:V[n]):Prop:=1 < p&MemW1p Ω p u g&∀ φ:R[n],∀ h:V[n],MemW1p Ω p φ h->HasZeroTrace Ω p φ h->it[(fluxPairDensity p γ g h),(μ[Ω])]&(∫ x,fluxPairDensity p γ g h x ∂μ[Ω])=0
local notation "WS[" A "," B "," C "," D "," E "]"=>IsWeakSolution A B C D E
def dnPairing {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (g h:V[n]):RR:=∫ x,fluxPairDensity p γ g h x ∂μ[Ω]
def energy {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (g:V[n]):RR:=(1 / p) * ∫ x,γ x * ‖g x‖ ^ p ∂μ[Ω]
def SameNonlinearDN {n:NN} (Ω:O[n]) (p:RR) (γ₁ γ₂:R[n]):Prop:=∀ (f:R[n]) (gf:V[n]),MemW1p Ω p f gf->∀ (u₁:R[n]) (g₁:V[n]) (u₂:R[n]) (g₂:V[n]),WS[Ω,p,γ₁,u₁,g₁]->ST[Ω,p,u₁,f,g₁,gf]->WS[Ω,p,γ₂,u₂,g₂]->ST[Ω,p,u₂,f,g₂,gf]->∀ (H:R[n]) (hH:V[n]),MemW1p Ω p H hH->it[(fluxPairDensity p γ₁ g₁ hH),(μ[Ω])]&it[(fluxPairDensity p γ₂ g₂ hH),(μ[Ω])]&dnPairing Ω p γ₁ g₁ hH=dnPairing Ω p γ₂ g₂ hH
def forwardState {n:NN} (Ω:O[n]) (p:RR)
    (γ f:R[n]) (gf:V[n]):
    (R[n]) × (V[n]):=by
  classical
  exact if h:∃ s:(R[n]) × (V[n]),
      WS[Ω,p,γ,s.1,s.2]&ST[Ω,p,s.1,f,s.2,gf] then
    Classical.choose h
  else (0,0)
def forwardEnergy {n:NN} (Ω:O[n]) (p:RR) (γ f:R[n]) (gf:V[n]):RR:=energy Ω p γ (forwardState Ω p γ f gf).2
def forwardFluxPairing {n:NN} (Ω:O[n]) (p:RR) (γ f:R[n]) (gf:V[n]) (_H:R[n]) (hH:V[n]):RR:=dnPairing Ω p γ (forwardState Ω p γ f gf).2 hH
def reducedEnergy {n:NN} (Ω:O[n]) (p:RR) (γ f:R[n]) (gf:V[n]) (H:R[n]) (hH:V[n]) (t:RR):RR:=forwardEnergy Ω p γ (fun x=>f x + t * H x) (fun x=>gf x + t • hH x) - forwardEnergy Ω p γ f gf - t * forwardFluxPairing Ω p γ f gf H hH
def reducedEnergyQuotient {n:NN} (Ω:O[n]) (p:RR) (γ f:R[n]) (gf:V[n]) (H:R[n]) (hH:V[n]) (t:RR):RR:=(2 / t ^ 2) * reducedEnergy Ω p γ f gf H hH t
def quadraticBoundaryValue {n:NN} (Ω:O[n]) (p:RR) (γ f:R[n]) (gf:V[n]) (H:R[n]) (hH:V[n]):RR:=limUnder (𝓝[≠] (0:RR)) (reducedEnergyQuotient Ω p γ f gf H hH)
def SameFluxAtOneDatum {n:NN} (Ω:O[n]) (p:RR) (γ₁ γ₂ f:R[n]) (gf:V[n]):Prop:=∀ (u₁:R[n]) (g₁:V[n]) (u₂:R[n]) (g₂:V[n]),WS[Ω,p,γ₁,u₁,g₁]->ST[Ω,p,u₁,f,g₁,gf]->WS[Ω,p,γ₂,u₂,g₂]->ST[Ω,p,u₂,f,g₂,gf]->∀ (H:R[n]) (hH:V[n]),MemW1p Ω p H hH->it[(fluxPairDensity p γ₁ g₁ hH),(μ[Ω])]&it[(fluxPairDensity p γ₂ g₂ hH),(μ[Ω])]&dnPairing Ω p γ₁ g₁ hH=dnPairing Ω p γ₂ g₂ hH
abbrev JetIndex (n k:NN):=Σ q:J[k],Sym I[n] q.1
def jetIndexWord {n k:NN} (a:JetIndex n k):List I[n]:=a.2.1.toList
def jetBaseIndex (n k:NN):JetIndex n k:=
  ⟨⟨0,Nat.succ_pos _⟩,⟨(0:Multiset I[n]),by simp⟩⟩
def coordinatePartial {n:NN} {E:Type*} [NormedAddCommGroup E] [NormedSpace RR E] (i:I[n]) (f:E[n]->E) (x:E[n]):E:=fderiv RR f x (es[i,1])
local notation "cp[" i "," f "," x "]"=>coordinatePartial i f x
def coordinateWord {n:NN} {E:Type*} [NormedAddCommGroup E] [NormedSpace RR E]: List I[n]->(E[n]->E)->E[n]->E | [],f=>f | i::w,f=>coordinatePartial i (coordinateWord w f)
structure HasWeakCoordinateDerivative {n:NN} (Ω:S[n])
    (w:List I[n]) (f g:R[n]):Prop where
  locallyIntegrable_f:LocallyIntegrableOn f Ω volume
  locallyIntegrable_g:LocallyIntegrableOn g Ω volume
  integral_identity:∀ φ:TestFunction (⊤:O[n]) RR (⊤:ℕ∞),
    tsupport φ.toFun<:Ω->
    (∫ x,f x * coordinateWord w φ.toFun x ∂vr[Ω])=
      (-1)^w.length * (∫ x,g x * φ.toFun x ∂vr[Ω])
abbrev HkAmbient (n k:NN) (Ω:S[n]):=PiLp 2 (fun _:JetIndex n k=>Lp RR 2 (vr[Ω]))
def IsHkJet {n k:NN} {Ω:S[n]} (U:HkAmbient n k Ω):Prop:=∀ a:JetIndex n k,HasWeakCoordinateDerivative Ω (jetIndexWord a) (U (jetBaseIndex n k)) (U a)
def Hk (n k:NN) (Ω:S[n]):={U:HkAmbient n k Ω // IsHkJet U}
def hkCoordinate {n k:NN} {Ω:S[n]} (U:Hk n k Ω) (a:JetIndex n k):Lp RR 2 (vr[Ω]):=U.val a
def hkBase {n k:NN} {Ω:S[n]} (U:Hk n k Ω):R[n]:=hkCoordinate U (jetBaseIndex n k)
def hkNorm {n k:NN} {Ω:S[n]} (U:Hk n k Ω):RR:=‖U.val‖
def hkScaledNorm {n k:NN} {Ω:S[n]} (h:RR) (U:Hk n k Ω):RR:=Real.sqrt (∑ a:JetIndex n k,(h^a.1.1 * ‖hkCoordinate U a‖)^2)
abbrev VectorHk (n r k:NN) (Ω:S[n]):=I[r]->Hk n k Ω
def vectorHkBase {n r k:NN} {Ω:S[n]} (U:VectorHk n r k Ω) (x:E[n]):E[r]:=WithLp.toLp 2 (fun i=>hkBase (U i) x)
def vectorHkNorm {n r k:NN} {Ω:S[n]} (U:VectorHk n r k Ω):RR:=Real.sqrt (∑ i:I[r],(hkNorm (U i))^2)
def vectorHkDistance {n r k:NN} {Ω:S[n]} (U V:VectorHk n r k Ω):RR:=Real.sqrt (∑ i:I[r],‖(U i).val - (V i).val‖^2)
def essentialSupNorm {n:NN} {E:Type*} [NormedAddCommGroup E] (f:E[n]->E):RR:=(eLpNorm f ∞ volume).toReal
def profilePhase (p χ:RR):RR:=-(p/(2*(p-1)))*χ+(p-2)/(4*(p-1))*Real.sin (2*χ)
def profilePeriod (p:RR):RR:=Real.pi*p/(p-1)
local notation "pr[" p "]"=>profilePeriod p
def inverseProfilePhase (p:RR):RR->RR:=Function.invFun (profilePhase p)
def profileRadius (p s:RR):RR:=Real.exp ((p-2)/(2*(p-1))*Real.sin (inverseProfilePhase p s)^2)
def wolffWave (p s:RR):RR:=profileRadius p s*Real.cos (inverseProfilePhase p s)
def wolffSlope (p s:RR):RR:=profileRadius p s*Real.sin (inverseProfilePhase p s)
def profileD (p s:RR):RR:=(wolffWave p s)^2+(p-1)*(wolffSlope p s)^2
def cellWeight (p s:RR):RR:=profileRadius p s^(-p)
def cellB11 (p s:RR):RR:=profileRadius p s^(p-4)*((p-1)*(wolffWave p s)^2+(wolffSlope p s)^2)
def cellB12 (p s:RR):RR:=profileRadius p s^(p-4)*(p-2)*wolffWave p s*wolffSlope p s
def cellB22 (p s:RR):RR:=profileRadius p s^(p-4)*profileD p s
def cellOperator (p:RR) (v:RR->RR) (s:RR):RR:=(p-1)*(cellB11 p s*v s+cellB12 p s*deriv v s)+ deriv (fun t=>cellB12 p t*v t+cellB22 p t*deriv v t) s
def cellMomentAmplitude (p:RR) (F:RR->RR):RR:=∫ s in (0:RR)..profilePeriod p,cellWeight p s*wolffWave p s*F s
def cellMomentPhase (p:RR) (F:RR->RR):RR:=∫ s in (0:RR)..profilePeriod p,cellWeight p s*wolffSlope p s*F s
def transportAction (p:RR) (a b v:RR->RR) (s:RR):RR:=p*a s*v s+2*b s*deriv v s+deriv b s*v s
def transportResidual (p:RR) (F:RR->RR) (e1 e2 t1 t2 s:RR):RR:=e1*transportAction p (cellB11 p) (cellB12 p) (wolffWave p) s+ e2*transportAction p (cellB12 p) (cellB22 p) (wolffWave p) s+ t1*transportAction p (cellB11 p) (cellB12 p) (wolffSlope p) s+ t2*transportAction p (cellB12 p) (cellB22 p) (wolffSlope p) s+F s
def transportFamily {n:NN} (p:RR) (a b:I[n]) (F:E[n] × RR->RR) (ell theta:R[n]) (z:E[n] × RR):RR:=transportResidual p (fun s=>F (z.1,s)) (cp[a,ell,z.1]) (cp[b,ell,z.1]) (cp[a,theta,z.1]) (cp[b,theta,z.1]) z.2
def complexSlowField {n:NN} (ell theta:R[n]) (x:E[n]):ℂ:=(ell x:ℂ)+Complex.I*(theta x:ℂ)
def coordinateDbar {n:NN} (a b:I[n]) (f:Z[n]) (x:E[n]):ℂ:=cp[a,f,x]+Complex.I*cp[b,f,x]
def IsCellTransportFamily {n:NN} (p:RR) (U:S[n]) (a b:I[n]) (F:E[n] × RR->RR) (ell theta:R[n]) (v:E[n] × RR->RR):Prop:=C∞[v,(U ×ˢ (univ:Set RR))]&∀ x∈U,Function.Periodic (fun s=>v (x,s)) (pr[p])&∀ s,cellOperator p (fun t=>v (x,t)) s+transportFamily p a b F ell theta (x,s)=0
def IsNormalizedCellFamily {n:NN} (p:RR) (U:S[n]) (F v:E[n] × RR->RR):Prop:=C∞[v,(U ×ˢ (univ:Set RR))]&∀ x∈U,Function.Periodic (fun s=>v (x,s)) (pr[p])&(∀ s,cellOperator p (fun t=>v (x,t)) s=F (x,s))&cellMomentAmplitude p (fun s=>v (x,s))=0&cellMomentPhase p (fun s=>v (x,s))=0
def HasCompactSlowSupport {n:NN} (v:E[n] × RR->RR):Prop:=∃ K:S[n],IsCompact K&∀ x∉K,∀ s,v (x,s)=0
def IsFastPeriodic {n:NN} (T:RR) (F:E[n] × RR->RR):Prop:=∀ x,Function.Periodic (fun s=>F (x,s)) T
structure SmoothProfileCoefficients (n:NN) (T:RR) where
  ell:NN->R[n]
  theta:NN->R[n]
  corrector:NN->E[n] × RR->RR
  ell_smooth:∀ j,C∞[(ell j)]
  theta_smooth:∀ j,C∞[(theta j)]
  corrector_smooth:∀ j,C∞[(corrector j)]
  ell_compact:∀ j,cs[(ell j)]
  theta_compact:∀ j,cs[(theta j)]
  corrector_compact:∀ j,HasCompactSlowSupport (corrector j)
  corrector_periodic:∀ j,IsFastPeriodic T (corrector j)
def finiteAmplitudeFamily {n:NN} (f:NN->R[n]) (M:NN) (z:E[n] × RR):RR:=∑ j∈Finset.range M,z.2^j*f j z.1
local notation "FA[" A "," B "," C "]"=>finiteAmplitudeFamily A B C
def finiteProfileFamily {n:NN} (p:RR) (v:NN->E[n] × RR->RR) (M:NN) (z:(E[n] × RR) × RR):RR:=wolffWave p z.1.2+∑ j∈Finset.range M,z.2^(j+1)*v j z.1
def amplitudeFamilyAt {n:NN} (ell:E[n] × RR->RR) (h:RR) (x:E[n]):RR:=ell (x,h)
def profileFamilyAt {n:NN} (W:(E[n] × RR) × RR->RR) (h:RR) (z:E[n] × RR):RR:=W (z,h)
def approximationPhase {n:NN} (h:RR) (b:I[n]) (theta:R[n]) (x:E[n]):RR:=x b/h+theta x
def approximationExponent {n:NN} (h:RR) (a:I[n]) (ell:R[n]) (x:E[n]):RR:=x a/h+ell x
def approximationWave {n:NN} (h:RR) (a b:I[n]) (ell theta:R[n]) (W:E[n] × RR->RR) (x:E[n]):RR:=Real.exp (approximationExponent h a ell x)*W (x,approximationPhase h b theta x)
def physicalNormalizedGradient {n:NN} (h:RR) (a b:I[n]) (ell theta:R[n]) (W:E[n] × RR->RR) (x:E[n]):E[n]:=(h*Real.exp (-approximationExponent h a ell x)) • ∇ (approximationWave h a b ell theta W) x
def euclideanDivergence {n:NN} (F:V[n]) (x:E[n]):RR:=∑ i:I[n],cp[i,(fun y=>F y i),x]
def physicalNormalizedResidual {n:NN} (p h:RR) (a b:I[n]) (logWeight ell theta:R[n]) (W:E[n] × RR->RR) (x:E[n]):RR:=h^p*Real.exp (-logWeight x)*Real.exp (-((p-1)*approximationExponent h a ell x))* euclideanDivergence (fun y=>(Real.exp (logWeight y)*‖∇ (approximationWave h a b ell theta W) y‖^(p-2)) • ∇ (approximationWave h a b ell theta W) y) x
def profileCutoffRadius (p:RR):RR:=Real.exp (-|(p-2)/(2*(p-1))|)/2
def scaledCoordinateLInftyCNorm {n:NN} (h:RR) (r:NN) (K:S[n]) (f:R[n]):ENNReal:=sSup (({0}:Set ENNReal) ∪ {v | ∃ k:NN,k≤r&∃ is:I[k]->I[n],v=eLpNormEssSup (fun x=>h^k*coordinateWord (List.ofFn is) f x) (vr[K])})
instance closureCompactSpace {n:NN} (D:D[n]):CompactSpace (Cl[D]):=isCompact_iff_compactSpace.mp D.bounded.isCompact_closure
def ClosedC1Jet {n:NN} (D:D[n]) (a:NR):={j:C(Cl[D],RR) × C(Cl[D],E[n]) // MemHolder a (j.2:Cl[D]->E[n])}
def closedC1JetDistance {n:NN} (D:D[n]) (a:NR) (f g:ClosedC1Jet D a):RR:=‖f.1.1-g.1.1‖+‖f.1.2-g.1.2‖+ (nnHolderNorm a (fun x=>f.1.2 x-g.1.2 x):RR)
instance closedC1JetTopology {n:NN} (D:D[n]) (a:NR):TopologicalSpace (ClosedC1Jet D a):=TopologicalSpace.generateFrom {U | ∃ (f:ClosedC1Jet D a) (r:RR),0<r&U={g | closedC1JetDistance D a f g<r}}
def SmoothC1AlphaWeight {n:NN} (D:D[n]) (a:NR):={j:ClosedC1Jet D a // ∃ γ:R[n],PW[o[D],γ]&(∀ x:Cl[D],j.1.1 x=γ x)&(∀ x:Cl[D],j.1.2 x=∇ γ x)}
def smoothC1AlphaWeightRepresentative {n:NN} {D:D[n]} {a:NR} (w:SmoothC1AlphaWeight D a):R[n]:=Classical.choose w.2
structure SmoothBoundaryAtlas {m:NN} (D:B[m]) where
  N:NN
  chart:I[N]->OpenPartialHomeomorph X[m] X[m]
  smooth:∀ i,C∞[(chart i)]
  inverse_smooth:∀ i,C∞[(chart i).symm]
  side:∀ i,∀ x∈(chart i).source,
    (x∈Ω[D] ↔ 0<(chart i x) (Fin.last m))
  target_bounded:∀ i,Bornology.IsBounded (chart i).target
  interiorCutoff:T[(⊤:O[m+1])]
  interior_support:tsupport interiorCutoff.toFun<:Ω[D]
  boundaryCutoff:I[N]->T[(⊤:O[m+1])]
  boundary_support:∀ i,tsupport (boundaryCutoff i).toFun<:(chart i).source
  partition:∀ x∈Ω[D],
    interiorCutoff.toFun x+∑ i,(boundaryCutoff i).toFun x=1
  cover:∀ x∈Γ[D],∃ i,x∈(chart i).source
local notation "At[" A "]"=>SmoothBoundaryAtlas A
def boundaryFlatEmbedding {m:NN} (y:E[m]):X[m]:=WithLp.toLp 2 (Fin.lastCases (0:RR) (fun i:I[m]=>y i))
def boundaryZeroExtension {m:NN} (D:B[m])
    (f:bd[D]) (x:X[m]):RR:=by
  classical
  exact if hx:x∈Γ[D] then f ⟨x,hx⟩ else 0
local notation "ZE[" A "," B "]"=>boundaryZeroExtension A B
def boundaryLocalizedCoordinate {m:NN} (D:B[m]) (A:At[D]) (f:bd[D]) (i:I[A.N]):R[m]:={y | boundaryFlatEmbedding y∈(A.chart i).target}.indicator (fun y=>(A.boundaryCutoff i).toFun ((A.chart i).symm (boundaryFlatEmbedding y)) * ZE[D,f] ((A.chart i).symm (boundaryFlatEmbedding y)))
def BoundedC2HolderFrame (m:NN) (a:NR):={f:R[m] // ContDiff RR 2 f&(∀ j:NN,j≤2->∃ M:RR,∀ x,‖iteratedFDeriv RR j f x‖≤M)&MemHolder a (iteratedFDeriv RR 2 f)}
def boundedC2Jet {m:NN} {a:NR}
    (f:BoundedC2HolderFrame m a) (j:I[3]):
    E[m] →ᵇ E[m] [×(j:NN)]→L[RR] RR:=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (iteratedFDeriv RR (j:NN) f.1)
    (f.2.1.continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ j.2))
    (Classical.choose (f.2.2.1 j (by omega)))
    (Classical.choose_spec (f.2.2.1 j (by omega)))
def boundedC2HolderDistance {m:NN} {a:NR} (f g:BoundedC2HolderFrame m a):RR:=(∑ j:I[3],dist (boundedC2Jet f j) (boundedC2Jet g j))+ (nnHolderNorm a (fun x=>iteratedFDeriv RR 2 f.1 x-iteratedFDeriv RR 2 g.1 x):RR)
def FullBoundaryC2Holder {m:NN} (D:B[m]) (a:NR):={f:bd[D] // ∀ (A:At[D]) (i:I[A.N]),ContDiff RR 2 (boundaryLocalizedCoordinate D A f i)&(∀ j:NN,j≤2->∃ M:RR,∀ x,‖iteratedFDeriv RR j (boundaryLocalizedCoordinate D A f i) x‖≤M)&MemHolder a (iteratedFDeriv RR 2 (boundaryLocalizedCoordinate D A f i))}
def fullBoundaryC2Frame {m:NN} {D:B[m]} {a:NR} (f:FullBoundaryC2Holder D a) (A:At[D]) (i:I[A.N]):BoundedC2HolderFrame m a:=⟨boundaryLocalizedCoordinate D A f.1 i,f.2 A i⟩
def fullBoundaryC2AtlasDistance {m:NN} (D:B[m]) (a:NR) (A:At[D]) (f g:FullBoundaryC2Holder D a):RR:=∑ i:I[A.N],boundedC2HolderDistance (fullBoundaryC2Frame f A i) (fullBoundaryC2Frame g A i)
instance fullBoundaryC2HolderTopology {m:NN} (D:B[m]) (a:NR):TopologicalSpace (FullBoundaryC2Holder D a):=TopologicalSpace.generateFrom {U | ∃ (A:At[D]) (f:FullBoundaryC2Holder D a) (r:RR),0<r&U={g | fullBoundaryC2AtlasDistance D a A f g<r}}
def SmoothBoundaryFunction {m:NN} (D:B[m]) (f:bd[D]):Prop:=∀ (A:At[D]) (i:I[A.N]),C∞[(boundaryLocalizedCoordinate D A f i)]
def SameBoundaryDN {m:NN} (D:B[m]) (p:RR) (γ1 γ2:r[m]) (f:bd[D]):Prop:=∀ F:r[m],ContDiff RR 1 F->(∀ x:Γ[D],F x=f x)->SameFluxAtOneDatum o[D] p γ1 γ2 F (∇ F)
def SameFullC2DNGermAt {m:NN} (D:B[m]) (p:RR) (a:NR) (γ1 γ2:r[m]) (f0:bd[D]):Prop:=∃ V:Set (FullBoundaryC2Holder D a),IsOpen V&(∃ v0∈V,v0.1=f0)&∀ v∈V,SameBoundaryDN D p γ1 γ2 v.1
instance smoothC1AlphaWeightTopology {n:NN} (D:D[n]) (a:NR):TopologicalSpace (SmoothC1AlphaWeight D a):=inferInstanceAs (TopologicalSpace {j:ClosedC1Jet D a // ∃ γ:R[n],PW[o[D],γ]&(∀ x:Cl[D],j.1.1 x=γ x)&(∀ x:Cl[D],j.1.2 x=∇ γ x)})
abbrev MatrixField (n:NN):=E[n]->Matrix I[n] I[n] RR
local notation "A[" A "]"=>MatrixField A
def SmoothPositiveMatrix {n:NN} (U:S[n]) (A:A[n]):Prop:=(∀ i j,C∞[(fun x=>A x i j),U])&∀ x∈U,(A x).PosDef
local notation "SPD[" A "," B "]"=>SmoothPositiveMatrix A B
def fluxDerivative {n:NN} (p γ:RR) (a:E[n]):E[n] →L[RR] E[n]:=(γ * ‖a‖ ^ (p-2)) • ContinuousLinearMap.id RR E[n] + ((γ * ‖a‖ ^ (p-2) * (p-2) / ‖a‖ ^ 2) • innerSL RR a).smulRight a
def linearizedConductivity {n:NN} (p:RR) (γ:R[n]) (a:V[n]):A[n]:=fun x i j=>fluxDerivative p (γ x) (a x) (es[j,(1:RR)]) i
def linearizedSqrtAction {n:NN} (p γ:RR) (a v:E[n]):E[n]:=Real.sqrt (γ * ‖a‖ ^ (p-2)) • (v + (((Real.sqrt (p-1)-1) * ⟪a,v⟫_RR / ‖a‖ ^ 2) • a))
local notation "LS[" A "," B "," C "," D "]"=>linearizedSqrtAction A B C D
def boundaryJoinedRegular {n:NN} (Ω:S[n]) (a:V[n]) (Γ:S[n]):S[n]:={z | ∃ x:E[n],z∈connectedComponentIn (Ω∩{y | a y≠0}) x&∃ b∈Γ,b∈closure (connectedComponentIn (Ω∩{y | a y≠0}) x)}
def matrixOperator {n:NN} (A:A[n]) (φ:R[n]) (x:E[n]):RR:=∑ i:I[n],fderiv RR (fun y=>∑ j:I[n],A y i j * fderiv RR φ y (es[j,(1:RR)])) x (es[i,(1:RR)])
def matrixPairDensity {n:NN} (A:A[n]) (g h:V[n]) (x:E[n]):RR:=∑ i:I[n],∑ j:I[n],A x i j * g x j * h x i
def IsMatrixWeakSolution {n:NN} (Ω:O[n]) (A:A[n]) (f u:R[n]) (g:V[n]):Prop:=MemW1p Ω 2 u g&∀ (φ:R[n]) (h:V[n]),MemW1p Ω 2 φ h->HasZeroTrace Ω 2 φ h->it[(matrixPairDensity A g h),(μ[Ω])]&it[(fun x=>f x * φ x),(μ[Ω])]&(∫ x,matrixPairDensity A g h x ∂μ[Ω])=∫ x,f x * φ x ∂μ[Ω]
def productDomain {n:NN} (Ω:O[n]):Opens (E[n] × E[n]):=⟨(Ω:S[n]) ×ˢ (Ω:S[n]),Ω.isOpen.prod Ω.isOpen⟩
local notation "P[" A "]"=>productDomain A
abbrev ProductTest {n:NN} (Ω:O[n]):=TestFunction (P[Ω]) RR (⊤:ℕ∞)
def offDiagonal {n:NN} (U:S[n]):Set (E[n] × E[n]):={z | z.1∈U&z.2∈U&z.1≠z.2}
def kernelDistribution {n:NN} (Ω:O[n]) (K:K[n]):𝓓'(P[Ω],RR):=Distribution.ofFun (P[Ω]) K (vr[(P[Ω]:Set (E[n] × E[n]))]) ⊤
def matrixFirstTestOperator {n:NN} (A:A[n]) (Ψ:K[n]) (z:E[n] × E[n]):RR:=matrixOperator A (fun x=>Ψ (x,z.2)) z.1
def matrixSecondTestOperator {n:NN} (A:A[n]) (Ψ:K[n]) (z:E[n] × E[n]):RR:=matrixOperator A (fun y=>Ψ (z.1,y)) z.2
def MatrixKernelProperties {n:NN} (Ω:O[n]) (A:A[n]) (K:K[n]) (T:𝓓'(P[Ω],RR)):Prop:=C∞[K,(offDiagonal (Ω:S[n]))]&LocallyIntegrableOn K (P[Ω]:Set (E[n] × E[n])) volume&(∀ x∈(Ω:S[n]),∀ y∈(Ω:S[n]),K (x,y)=K (y,x))&(∀ y∈(Ω:S[n]),LocallyIntegrableOn (fun x=>K (x,y)) (Ω:S[n]) volume&∀ φ:T[Ω],it[(fun x=>K (x,y) * (-matrixOperator A φ x)),(μ[Ω])]&(∫ x,K (x,y) * (-matrixOperator A φ x) ∂μ[Ω])=φ y)&(∀ Ψ:ProductTest Ω,it[(fun z=>Ψ z * K z),(vr[(P[Ω]:Set (E[n] × E[n]))])]&T Ψ=∫ z,Ψ z * K z ∂(vr[(P[Ω]:Set (E[n] × E[n]))]))&(∀ Ψ:ProductTest Ω,it[(fun z=>K z * (-matrixFirstTestOperator A Ψ z)),(vr[(P[Ω]:Set (E[n] × E[n]))])]&it[(fun z=>K z * (-matrixSecondTestOperator A Ψ z)),(vr[(P[Ω]:Set (E[n] × E[n]))])]&(∫ z,K z * (-matrixFirstTestOperator A Ψ z) ∂(vr[(P[Ω]:Set (E[n] × E[n]))]))=∫ x,Ψ (x,x) ∂μ[Ω]&(∫ z,K z * (-matrixSecondTestOperator A Ψ z) ∂(vr[(P[Ω]:Set (E[n] × E[n]))]))=∫ x,Ψ (x,x) ∂μ[Ω])
def metricDensity {n:NN} (g:A[n]) (x:E[n]):RR:=Real.sqrt (Matrix.det (g x))
def conductivityMetric {n:NN} (A:A[n]):A[n]:=fun x=>(Matrix.det (A x)) ^ (1 / ((n:RR)-2)) • (A x)⁻¹
def coordinateAxis {n:NN} (i:I[n]):E[n]:=es[i,1]
def coordinateDerivative {n:NN} {E:Type*} [NormedAddCommGroup E] [NormedSpace RR E] (i:I[n]) (f:E[n]->E) (x:E[n]):E:=fderiv RR f x (coordinateAxis i)
local notation "CD[" A "," B "," C "]"=>coordinateDerivative A B C
def metricChristoffel {n:NN} (g:A[n]) (x:E[n]) (k i j:I[n]):RR:=(∑ l,(g x)⁻¹ k l * (CD[i,(fun y=>g y l j),x] + CD[j,(fun y=>g y i l),x] - CD[l,(fun y=>g y i j),x]))/2
def coordinateMetricLaplace {n:NN} (g:A[n]) (u:R[n]) (x:E[n]):RR:=∑ i,∑ j,(g x)⁻¹ i j * (CD[i,(coordinateDerivative j u),x] - ∑ k,metricChristoffel g x k i j * CD[k,u,x])
def coordinateHessian {n:NN} (u:R[n]) (x:E[n]):Matrix I[n] I[n] RR:=fun i j=>CD[i,(coordinateDerivative j u),x]
def metricPair {n:NN} (g:A[n]) (x u v:E[n]):RR:=∑ i,∑ j,g x i j * u i * v j
def linearizedMetric {n:NN} (p:RR) (γ:R[n]) (a:V[n]):A[n]:=conductivityMetric (linearizedConductivity p γ a)
def Harmonic {n:NN} (U:S[n]) (g:A[n]) (u:R[n]):Prop:=C∞[u,U]&∀ x∈U,coordinateMetricLaplace g u x=0
def HarmonicCoordinates {n:NN} (U:S[n]) (g:A[n]):Prop:=∀ i:I[n],Harmonic U g (fun x=>x i)
def offDiagonalDomain {n:NN} (S:O[n]):Opens (E[n]×E[n]):=⟨offDiagonal (S:S[n]),(S.isOpen.preimage continuous_fst).inter ((S.isOpen.preimage continuous_snd).inter (isClosed_eq continuous_fst continuous_snd).isOpen_compl)⟩
def productTestSwap {n:NN} (S:O[n]) (Ψ:ProductTest S):
    ProductTest S:=
  ⟨fun z=>Ψ (z.2,z.1),Ψ.contDiff.comp (contDiff_snd.prodMk contDiff_fst),
    Ψ.hasCompactSupport.comp_isClosedEmbedding
      (Homeomorph.prodComm E[n] E[n]).isClosedEmbedding,by
        intro z hz
        have ht:=tsupport_comp_subset_preimage (Ψ:K[n])
          continuous_swap hz
        have hm:=Ψ.tsupport_subset ht
        exact ⟨hm.2,hm.1⟩⟩
def firstMetricNegativeTest {n:NN} (S:O[n])
    (g:A[n]) (Ψ:ProductTest S):ProductTest S:=by
  classical
  exact if h:∃ φ:ProductTest S,∀ z:E[n]×E[n],
      φ z=-coordinateMetricLaplace g (fun x=>Ψ (x,z.2)) z.1 then
    Classical.choose h
  else 0
def MetricGreenData {n:NN} (S:O[n]) (g:A[n]) (G:K[n]) (T:𝓓'(P[S],RR)):Prop:=(∀ Ψ:ProductTest S,T (firstMetricNegativeTest S g Ψ)=∫ x,Ψ (x,x)*metricDensity g x ∂μ[S])&(∀ Ψ:ProductTest S,T Ψ=T (productTestSwap S Ψ))&C∞[G,(offDiagonal (S:S[n]))]&T.comp (TestFunction.monoCLM RR:𝓓(offDiagonalDomain S,RR) →L[RR] 𝓓(P[S],RR))=Distribution.ofFun (offDiagonalDomain S) (fun z: E[n]×E[n]=>metricDensity g z.1*G z*metricDensity g z.2) (vr[(offDiagonalDomain S:Set (E[n]×E[n]))]) ⊤
def symmetricHessians (n:NN):Submodule RR (Matrix I[n] I[n] RR) where
  carrier:={A | A.transpose=A}
  zero_mem':=Matrix.transpose_zero
  add_mem' {A B} hA hB:=by
    change A.transpose=A at hA
    change B.transpose=B at hB
    change (A+B).transpose=A+B
    rw [Matrix.transpose_add,hA,hB]
  smul_mem' c {A} hA:=by
    change A.transpose=A at hA
    change (c • A).transpose=c • A
    rw [Matrix.transpose_smul,hA]
abbrev ScalarSecondJet (n:NN):=RR × (I[n]->RR) × symmetricHessians n
def secondJetGradient {n:NN}:ScalarSecondJet n →ₗ[RR] (I[n]->RR) where
  toFun v:=v.2.1
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def secondJetHessian {n:NN}:ScalarSecondJet n →ₗ[RR] Matrix I[n] I[n] RR where
  toFun v:=v.2.2.val
  map_add' _ _:=rfl
  map_smul' _ _:=rfl
def secondJetLaplace {n:NN} (g:A[n]) (x:E[n]):ScalarSecondJet n →ₗ[RR] RR:=∑ i:I[n],∑ j:I[n],(g x)⁻¹ i j • ((Matrix.entryLinearMap RR RR i j).comp secondJetHessian - ∑ k:I[n],metricChristoffel g x k i j • (LinearMap.proj k).comp secondJetGradient)
def scalarSecondJet {n:NN} (u:R[n]) (x:E[n]):ScalarSecondJet n:=by
  classical
  exact (u x,fun i=>CD[i,u,x],
    if h:(coordinateHessian u x).transpose=coordinateHessian u x then
      ⟨coordinateHessian u x,h⟩
    else 0)
def greenPoleSecondJet {n:NN} (G:K[n]) (P:E[n]) {U:S[n]} (z:U):ScalarSecondJet n:=scalarSecondJet (fun x=>G (x,(z:E[n]))) P
def greenFiniteCombination {n k:NN} (u:I[k]->R[n]) (c:I[k]->RR) (x:E[n]):RR:=∑ j,c j*u j x
local notation "GF[" A "," B "]"=>greenFiniteCombination A B
def graphHorizontalProjection (m:NN) (x:X[m]):E[m]:=WithLp.toLp 2 (fun i:I[m]=>x i.castSucc)
def unitSphereArea (n:NN):RR:=((volume:Measure E[n]).toSphere Set.univ).toReal
def pullbackMetric {n:NN} (g:A[n])
    (F:V[n]) (x:E[n]):Matrix I[n] I[n] RR:=
  let J:Matrix I[n] I[n] RR:=
    fun i j=>fderiv RR F x (coordinateAxis j) i
  J.transpose * g (F x) * J
def secondMetricNegativeTest {n:NN} (S:O[n]) (g:A[n]) (Ψ:ProductTest S):ProductTest S:=productTestSwap S (firstMetricNegativeTest S g (productTestSwap S Ψ))
def dilatedDomain {n:NN} (S:O[n]) (lam:RR):O[n]:=⟨{x | lam • x∈(S:S[n])},S.isOpen.preimage (lam • ContinuousLinearMap.id RR E[n]).continuous⟩
def dilatedMetric {n:NN} (g:A[n]) (lam:RR):A[n]:=fun x=>g (lam • x)
def dilatedKernel {n:NN} (G:K[n]) (lam:RR):K[n]:=fun z=>lam^(n-2)*G (lam • z.1,lam • z.2)
def productDilationTestCLM {n:NN} (S:O[n]) (lam:RR):
    𝓓(P[(dilatedDomain S lam)],RR) →L[RR] 𝓓(P[S],RR):=by
  classical
  exact if h:∃ L:
      𝓓(P[(dilatedDomain S lam)],RR) →L[RR] 𝓓(P[S],RR),
      ∀ Ψ z,L Ψ z=Ψ (lam⁻¹ • z.1,lam⁻¹ • z.2) then
    Classical.choose h
  else 0
def dilatedProductDistribution {n:NN} (S:O[n]) (T:𝓓'(P[S],RR)) (lam:RR):𝓓'(P[(dilatedDomain S lam)],RR):=(lam^(n+2))⁻¹ • T.comp (productDilationTestCLM S lam)
structure BoundaryDefiningFunctionData {n:NN} (D:D[n])
    (x:Γ[D]) where
  room:O[n]
  mem_room:(x:E[n])∈room
  rho:R[n]
  smooth:C∞[rho,(room:S[n])]
  zero:rho x=0
  derivative_ne_zero:fderivWithin RR rho (room:S[n]) x≠0
  local_domain:(room:S[n])∩Ω[D]=
    (room:S[n])∩{y | rho y<0}
def selectedBoundaryDefiningFunctionData {n:NN} (D:D[n])
    (x:Γ[D]):BoundaryDefiningFunctionData D x:=
  Classical.choice (by
    obtain ⟨U,hx,rho,hr,hzero,hne,hdom⟩:=D.smoothBoundary x x.property
    exact ⟨⟨U,hx,rho,hr,hzero,hne,hdom⟩⟩)
def boundaryOutwardUnitNormal {n:NN} (D:D[n])
    (x:Γ[D]):E[n]:=
  let d:=selectedBoundaryDefiningFunctionData D x
  let v:=(InnerProductSpace.toDual RR E[n]).symm (fderiv RR d.rho x)
  ‖v‖⁻¹ • v
def nonlinearFlux {n:NN} (p gamma:RR) (a:E[n]):E[n]:=(gamma*‖a‖^(p-2)) • a
def boundaryNonlinearNormalFlux {n:NN} (D:D[n]) (p:RR)
    (gamma u:R[n]) (x:E[n]):RR:=by
  classical
  exact if hx:x∈Γ[D] then
    ⟪nonlinearFlux p (gamma x) (∇ u x),boundaryOutwardUnitNormal D ⟨x,hx⟩⟫_RR
  else 0
def mixedCoordinateDirection {n r:NN} (i:I[n] ⊕ I[r]):E[n] × E[r]:=
  match i with
  | Sum.inl j=>(es[j,1],0)
  | Sum.inr j=>(0,es[j,1])
def mixedScalarPartial {n r:NN} (i:I[n] ⊕ I[r]) (f:E[n] × E[r]->RR) (x:E[n] × E[r]):RR:=fderiv RR f x (mixedCoordinateDirection i)
def mixedScalarWord {n r:NN}: List (I[n] ⊕ I[r])->(E[n] × E[r]->RR)->E[n] × E[r]->RR | [],f=>f | i::w,f=>mixedScalarPartial i (mixedScalarWord w f)
def mixedVectorWord {n r s:NN} (w:List (I[n] ⊕ I[r])) (C:E[n] × E[r]->E[s]) (x:E[n] × E[r]):E[s]:=WithLp.toLp 2 (fun i=>mixedScalarWord w (fun q=>C q i) x)
def quadraticReaction {n r s:NN} (C:I[r]->I[r]->E[n] × E[r]->E[s]) (x:E[n]) (z:E[r]):E[s]:=∑ i,∑ j,(z i * z j) • C i j (x,z)
def flattenKappa (p:RR):RR:=Real.sqrt (p-1)
def flattenPhase (p s:RR):RR:=-inverseProfilePhase p s / flattenKappa p
def flattenInverse (p t:RR):RR:=profilePhase p (-flattenKappa p*t)
def baseFlatten {n:NN} (p h:RR) (x:E[n+2]):E[n+2]:=WithLp.toLp 2 (Fin.cases (x 0+h*Real.log (profileRadius p (x 1/h))) (Fin.cases (h*flattenPhase p (x 1/h)) (fun i:I[n]=>x i.succ.succ)))
def correctedSlowMap {n:NN} (h:RR) (ell theta:E[n+2] × RR->RR) (x:E[n+2]):E[n+2]:=x+h • (ell (x,h) • es[0,1]+ theta (x,h) • es[1,1])
def correctedFlatten {n:NN} (p h:RR) (ell theta:E[n+2] × RR->RR) (x:E[n+2]):E[n+2]:=baseFlatten p h (correctedSlowMap h ell theta x)
def correctedFlattenInverse {n:NN} (p h:RR) (ell theta:E[n+2] × RR->RR):V[n+2]:=Function.invFun (correctedFlatten p h ell theta)
def relativeAmplitude {n:NN} (p:RR) (d:SmoothProfileCoefficients (n+2) (pr[p]))
    (M:NN) (h:RR) (y:E[n+2]):RR:=
  let ell:=finiteAmplitudeFamily d.ell M
  let theta:=finiteAmplitudeFamily d.theta M
  let s:=flattenInverse p (y 1/h)
  finiteProfileFamily p d.corrector M
    ((correctedFlattenInverse p h ell theta y,s),h)/profileRadius p s
def relativeGradient {n:NN} (h:RR) (f:R[n+2]) (y:E[n+2]):E[n+2]:=f y • es[0,1]+h • ∇ f y
def transformedFlux {n:NN} (p gamma detJ:RR) (J:E[n] →L[RR] E[n]) (Z:E[n]):E[n]:=(gamma/detJ) • J ((‖J.adjoint Z‖^(p-2)) • J.adjoint Z)
def linearizedDerivative {n:NN} (p:RR)
    (d:SmoothProfileCoefficients (n+2) (pr[p])) (M:NN)
    (c:R[n+2]) (h:RR) (i j:I[n+2]) (y:E[n+2]):RR:=
  let ell:=finiteAmplitudeFamily d.ell M
  let theta:=finiteAmplitudeFamily d.theta M
  let x:=correctedFlattenInverse p h ell theta y
  let J:=fderiv RR (correctedFlatten p h ell theta) x
  fderiv RR (transformedFlux p (Real.exp (c x)) J.det J)
    (relativeGradient h (relativeAmplitude p d M h) y)
    (es[j,1]) i
def shiftedLinearizedRow {n:NN} (p:RR) (d:SmoothProfileCoefficients (n+2) (pr[p])) (M:NN) (c:R[n+2]) (h:RR) (f:R[n+2]) (i:I[n+2]) (y:E[n+2]):RR:=∑ j:I[n+2],linearizedDerivative p d M c h i j y* (h*cp[j,f,y]+(if j=0 then 1 else 0)*f y)
def transformedLinearizedOperator {n:NN} (p:RR)
    (d:SmoothProfileCoefficients (n+2) (pr[p])) (M:NN)
    (c:R[n+2]) (h:RR) (f:R[n+2]) (y:E[n+2]):RR:=
  let x:=correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M)
    (finiteAmplitudeFamily d.theta M) y
  (flattenKappa p*Real.exp (c x))⁻¹*
    ∑ i:I[n+2],(h*cp[i,(shiftedLinearizedRow p d M c h f i),y]+
      (if i=0 then p-1 else 0)*shiftedLinearizedRow p d M c h f i y)
structure SecondOrderCoefficients (n:NN) where
  zeroth:R[n]
  first:I[n]->R[n]
  second:I[n]->I[n]->R[n]
  zeroth_smooth:C∞[zeroth]
  first_smooth:∀ i,C∞[(first i)]
  second_smooth:∀ i j,C∞[(second i j)]
def secondOrderApply {n:NN} (h:RR) (q:SecondOrderCoefficients n) (f:R[n]) (y:E[n]):RR:=q.zeroth y*f y+(∑ i:I[n],h*q.first i y*cp[i,f,y])+ ∑ i:I[n],∑ j:I[n],h^2*q.second i j y* cp[i,(coordinatePartial j f),y]
def secondOrderFormalAdjoint {n:NN} (h:RR) (q:SecondOrderCoefficients n) (f:R[n]) (y:E[n]):RR:=h^2*(∑ i:I[n],∑ j:I[n],cp[j,(coordinatePartial i (fun z=>q.second i j z*f z)),y])- h*(∑ i:I[n],cp[i,(fun z=>q.first i z*f z),y])+q.zeroth y*f y
def quadraticPhase {n:NN} (K:RR) (y:E[n+2]):RR:=-K*(y 0)^2/2
def conjugatedSecondOrderAdjoint {n:NN} (K h:RR) (q:SecondOrderCoefficients (n+2)) (f:R[n+2]) (y:E[n+2]):RR:=Real.exp (-quadraticPhase K y)* secondOrderFormalAdjoint h q (fun z=>Real.exp (quadraticPhase K z)*f z) y
abbrev LocalL2 {n:NN} (Ω:O[n]):=Lp RR 2 (vr[(Ω:S[n])])
def averagedInverseCoordinates {n:NN} (p:RR) (x:E[n+2]):E[n+2]:=x+((2*flattenKappa p/p)⁻¹-1) • (x 1 • es[1,1])
def LocalGreenSecondJets:Prop:=
  ∀ {m:NN}
(hn:2 ≤ m+1)
    (S:O[m+1]) (g:A[(m+1)]) (hg:SPD[(S:S[m+1]),g])
    (T:𝓓'(P[S],RR)) (G:k[m])
    (hData:MetricGreenData S g G T)
    (hConn:IsConnected (S:S[m+1]))
    (cOuter cInner:X[m]) (R r:RR) (hR:0 < R) (hr:0 < r)
    (hInner:closure (Metric.ball cInner r)<:Metric.ball cOuter R)
    (hOuter:closure (Metric.ball cOuter R)<:(S:S[m+1]))
    (P:X[m]) (hP:P∈Metric.ball cInner r)
    {U:S[m+1]} (hU:IsOpen U) (hUne:U.Nonempty)
    (hUInner:U<:Metric.ball cInner r) (hSep:P ∉ closure U),
    let jet:U->ScalarSecondJet (m+1):=greenPoleSecondJet G P
    Submodule.span RR (range jet)=(-secondJetLaplace g P).ker&
      (∀ (c:RR) (b:J[m]->RR),
        ∃ v∈Submodule.span RR (range jet),v.1=c&v.2.1=b)&
      ∃ (k:NN) (z:I[k]->U),Function.Injective z&
        LinearIndependent RR (fun i=>jet (z i))&
        Submodule.span RR (range (fun i=>jet (z i)))=
          (-secondJetLaplace g P).ker
def LocalMetricContinuation:Prop:=∀ {m:NN} (hn:3 ≤ m+1) (S:O[m+1]) (g₁:A[(m+1)]) (hg₁:SPD[(S:S[m+1]),g₁]) (T₁:𝓓'(P[S],RR)) (G₁:k[m]) (hData₁:MetricGreenData S g₁ G₁ T₁) (g₂:A[(m+1)]) (hg₂:SPD[(S:S[m+1]),g₂]) (T₂:𝓓'(P[S],RR)) (G₂:k[m]) (hData₂:MetricGreenData S g₂ G₂ T₂) {W:S[m+1]} (hW:IsOpen W) (hWS:W<:(S:S[m+1])) {N:S[m+1]} (hN:IsOpen N) (h0N:(0: X[m])∈N) (hNS:N<:(S:S[m+1])) {Q:S[m]} (hQ:IsOpen Q) (h0Q:(0:E[m])∈Q) (q:R[m]) (hq:C∞[q,Q]) (hq0:q 0=0) (hDq0:fderiv RR q 0=0) (hKnown:{x∈N | x (Fin.last m) < q (graphHorizontalProjection m x)}<:W) (hCoord₁:HarmonicCoordinates (S:S[m+1]) g₁) (hCoord₂:HarmonicCoordinates (S:S[m+1]) g₂) (hMetric:EqOn g₁ g₂ W) (hGreen:EqOn G₁ G₂ (offDiagonal W)),∃ r > 0,ball (0:X[m]) r<:(S:S[m+1])&EqOn g₁ g₂ (ball 0 r)
def PairedGreenHessians:Prop:=∀ {m:NN} (hn:3 ≤ m+1) (S:O[m+1]) (g₁:A[(m+1)]) (hg₁:SPD[(S:S[m+1]),g₁]) (T₁:𝓓'(P[S],RR)) (G₁:k[m]) (hData₁:MetricGreenData S g₁ G₁ T₁) (g₂:A[(m+1)]) (hg₂:SPD[(S:S[m+1]),g₂]) (T₂:𝓓'(P[S],RR)) (G₂:k[m]) (hData₂:MetricGreenData S g₂ G₂ T₂) {W:S[m+1]} (hW:IsOpen W) (hWS:W<:(S:S[m+1])) {N:S[m+1]} (hN:IsOpen N) (h0N:(0: X[m])∈N) (hNS:N<:(S:S[m+1])) {Q:S[m]} (hQ:IsOpen Q) (h0Q:(0:E[m])∈Q) (q:R[m]) (hq:C∞[q,Q]) (hq0:q 0=0) (hDq0:fderiv RR q 0=0) (hKnown:{x∈N | x (Fin.last m) < q (graphHorizontalProjection m x)}<:W) (hCoord₁:HarmonicCoordinates (S:S[m+1]) g₁) (hCoord₂:HarmonicCoordinates (S:S[m+1]) g₂) (hMetric:EqOn g₁ g₂ W) (hGreen:EqOn G₁ G₂ (offDiagonal W)),∃ (q: X[m]) (r:RR),0 < r&IsCompact (cb[q,r])&cb[q,r]<:W&(0:X[m]) ∉ cb[q,r]&∃ (k:NN) (a:I[k]->ball q r) (ℓ:NN) (b:I[ℓ]->(I[k]->RR)) (V:S[m+1]),IsOpen V&(0:X[m])∈V&Function.Injective a&V<:(S:S[m+1])&(∀ x∈V,∀ i,x≠(a i:X[m]))&(∀ i,Harmonic V g₁ (GF[(fun j x=>G₁ (x,(a j:X[m]))),(b i)]))&(∀ i,Harmonic V g₂ (GF[(fun j x=>G₂ (x,(a j:X[m]))),(b i)]))&(∀ i,EqOn (GF[(fun j x=>G₁ (x,(a j:X[m]))),(b i)]) (GF[(fun j x=>G₂ (x,(a j:X[m]))),(b i)]) (W ∩ V))&LinearIndependent RR (fun i=>coordinateHessian (GF[(fun j x=>G₁ (x,(a j:X[m]))),(b i)]) 0)&(∀ H:Matrix J[m] J[m] RR,H∈Submodule.span RR (range fun i=>coordinateHessian (GF[(fun j x=>G₁ (x,(a j:X[m]))),(b i)]) 0) ↔ H.transpose= H&((g₁ 0)⁻¹ * H).trace=0)&(∀ i,GF[(fun j x=>G₁ (x,(a j:X[m]))),(b i)] 0=GF[(fun j x=>G₂ (x,(a j:X[m]))),(b i)] 0&fderiv RR (GF[(fun j x=>G₁ (x,(a j:X[m]))),(b i)]) 0=fderiv RR (GF[(fun j x=>G₂ (x,(a j:X[m]))),(b i)]) 0&coordinateHessian (GF[(fun j x=>G₁ (x,(a j:X[m]))),(b i)]) 0=coordinateHessian (GF[(fun j x=>G₂ (x,(a j:X[m]))),(b i)]) 0)
def PairedGreenCoordinates:Prop:=
  ∀ {m:NN}
(hn:3 ≤ m+1)
    (S:O[m+1]) (g₁:A[(m+1)]) (hg₁:SPD[(S:S[m+1]),g₁])
    (T₁:𝓓'(P[S],RR)) (G₁:k[m])
    (hData₁:MetricGreenData S g₁ G₁ T₁)
    (g₂:A[(m+1)]) (hg₂:SPD[(S:S[m+1]),g₂])
    (T₂:𝓓'(P[S],RR)) (G₂:k[m])
    (hData₂:MetricGreenData S g₂ G₂ T₂)
    {W:S[m+1]} (hW:IsOpen W) (hWS:W<:(S:S[m+1]))
    {N:S[m+1]} (hN:IsOpen N) (h0N:(0:X[m])∈N) (hNS:N<:(S:S[m+1]))
    {Q:S[m]} (hQ:IsOpen Q) (h0Q:(0:E[m])∈Q)
    (q:R[m]) (hq:C∞[q,Q])
    (hq0:q 0=0) (hDq0:fderiv RR q 0=0)
    (hKnown:{x∈N | x (Fin.last m) < q (graphHorizontalProjection m x)}<:W)
    (hMetric:EqOn g₁ g₂ W) (hGreen:EqOn G₁ G₂ (offDiagonal W)),
    ∃ (q:X[m]) (r:RR),0 < r&IsCompact (cb[q,r])&
      cb[q,r]<:W&(0:X[m]) ∉ cb[q,r]&
    ∃ (k:NN) (a:I[k]->ball q r)
      (c:J[m]->(I[k]->RR)) (ℓ:NN) (b:I[ℓ]->(I[k]->RR))
      (e₁ e₂:OpenPartialHomeomorph X[m] X[m]),
      (Function.Injective a&(0:X[m])∈e₁.source&(0:X[m])∈e₂.source&
      e₁.source<:(S:S[m+1])&e₂.source<:(S:S[m+1])&
      (∀ x∈e₁.source,∀ i,x≠(a i:X[m]))&
      (∀ x∈e₂.source,∀ i,x≠(a i:X[m]))&
      e₁.target=e₂.target&e₁ (0:X[m])=e₂ (0:X[m])&
      (∀ x∈e₁.source,∀ i,e₁ x i=
        GF[(fun j y=>G₁ (y,(a j:X[m]))),(c i)] x)&
      (∀ x∈e₂.source,∀ i,e₂ x i=
        GF[(fun j y=>G₂ (y,(a j:X[m]))),(c i)] x)&
      C∞[e₁,e₁.source]&C∞[e₁.symm,e₁.target]&
      C∞[e₂,e₂.source]&C∞[e₂.symm,e₂.target]&
      SPD[e₁.target,(pullbackMetric g₁ e₁.symm)]&
      SPD[e₂.target,(pullbackMetric g₂ e₂.symm)]&
      HarmonicCoordinates e₁.target (pullbackMetric g₁ e₁.symm)&
      HarmonicCoordinates e₂.target (pullbackMetric g₂ e₂.symm)&
      (∀ d:I[k]->RR,Harmonic e₁.target
        (pullbackMetric g₁ e₁.symm)
        (GF[(fun j y=>G₁ (y,(a j:X[m]))),d] ∘ e₁.symm))&
      (∀ d:I[k]->RR,Harmonic e₂.target
        (pullbackMetric g₂ e₂.symm)
        (GF[(fun j y=>G₂ (y,(a j:X[m]))),d] ∘ e₂.symm))&
      LinearIndependent RR (fun i=>coordinateHessian
        (GF[(fun j y=>G₁ (y,(a j:X[m]))),(b i)] ∘ e₁.symm) (e₁ (0:X[m])))&
      (∀ H:Matrix J[m] J[m] RR,
        H∈Submodule.span RR (range fun i=>coordinateHessian
          (GF[(fun j y=>G₁ (y,(a j:X[m]))),(b i)] ∘ e₁.symm) (e₁ (0:X[m]))) ↔
          H.transpose=H&(((pullbackMetric g₁ e₁.symm) (e₁ (0:X[m])))⁻¹ * H).trace=0)&
      (let O:=e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       IsOpen O&O<:e₁.target ∩ e₂.target&e₁ (0:X[m])∈closure O&
       EqOn e₁.symm e₂.symm O&
       ∀ d:I[k]->RR,EqOn
         (GF[(fun j y=>G₁ (y,(a j:X[m]))),d] ∘ e₁.symm)
         (GF[(fun j y=>G₂ (y,(a j:X[m]))),d] ∘ e₂.symm) O))&
      (let O:=e₁ '' (W ∩ (e₁.source ∩ e₂.source))
       EqOn (pullbackMetric g₁ e₁.symm) (pullbackMetric g₂ e₂.symm) O&
       EqOn (fun p=>G₁ (e₁.symm p.1,e₁.symm p.2))
         (fun p=>G₂ (e₂.symm p.1,e₂.symm p.2)) (offDiagonal O))&
      (∀ d:I[k]->RR,
        (GF[(fun j y=>G₁ (y,(a j:X[m]))),d] ∘ e₁.symm) (e₁ (0:X[m]))=
          (GF[(fun j y=>G₂ (y,(a j:X[m]))),d] ∘ e₂.symm) (e₁ (0:X[m]))&
        fderiv RR (GF[(fun j y=>G₁ (y,(a j:X[m]))),d] ∘ e₁.symm) (e₁ (0:X[m]))=
          fderiv RR (GF[(fun j y=>G₂ (y,(a j:X[m]))),d] ∘ e₂.symm) (e₁ (0:X[m]))&
        coordinateHessian (GF[(fun j y=>G₁ (y,(a j:X[m]))),d] ∘ e₁.symm) (e₁ (0:X[m]))=
          coordinateHessian (GF[(fun j y=>G₂ (y,(a j:X[m]))),d] ∘ e₂.symm) (e₁ (0:X[m])))
def LocalGreenSingularityAndDilation:Prop:=
  ∀ {m:NN}
(hn:2 ≤ m+1)
    (S:O[m+1]) (g:A[(m+1)]) (hg:SPD[(S:S[m+1]),g])
    (T:𝓓'(P[S],RR)) (G:k[m])
    (hData:MetricGreenData S g G T)
    (h0:(0:X[m])∈(S:S[m+1]))
    (B:O[m+1]) (hBc:IsCompact (closure (B:S[m+1])))
    (hBSclos:closure (B:S[m+1])<:(S:S[m+1]))
    (TB:𝓓'(P[B],RR)) (GB:k[m])
    (hDataB:MetricGreenData B g GB TB)
    (V:O[m+1]) (hVc:IsCompact (closure (V:S[m+1])))
    (hVBclos:closure (V:S[m+1])<:(B:S[m+1])),
    (
    (∃ H:k[m],C∞[H,((V:S[m+1]) ×ˢ (V:S[m+1]))]&
      EqOn (fun p:X[m] × X[m]=>G p-GB p) H (offDiagonal (V:S[m+1]))&
      T.comp (TestFunction.monoCLM RR:
        𝓓(P[V],RR) →L[RR] 𝓓(P[S],RR)) -
      TB.comp (TestFunction.monoCLM RR:
        𝓓(P[V],RR) →L[RR] 𝓓(P[B],RR))=
      Distribution.ofFun (P[V])
        (fun p:X[m] × X[m]=>metricDensity g p.1*H p*metricDensity g p.2)
        (vr[(P[V]:Set (X[m] × X[m]))]) ⊤)&
    (∃ rho > 0,cb[(0:X[m]),rho]<:(S:S[m+1])&
      ((m+1=2)->∃ C0:RR,0 ≤ C0&
        ∀ x∈cb[(0:X[m]),rho],∀ y∈cb[(0:X[m]),rho],x≠y->
          |G (x,y)+(2*Real.pi)⁻¹*Real.log (dist x y)| ≤ C0)&
      ((3 ≤ m+1)->∃ C0:RR,0≤C0&
        ∀ x∈cb[(0:X[m]),rho],∀ q∈cb[(0:X[m]),rho],x≠q->
          dist x q^((m+1)-2)*
            |G (x,q)-(1/((((m+1)-2:NN):RR)*unitSphereArea (m+1)))/
              (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C0*dist x q)&
      ∀ j:NN,∃ C:RR,0 ≤ C&
        (((m+1)=2)->∀ x∈cb[(0:X[m]),rho],
          ∀ y∈cb[(0:X[m]),rho],x≠y->
            ∀ k:NN,0 < k->k ≤ j->‖iteratedFDeriv RR k G (x,y)‖ ≤ C/dist x y^k)&
        ((3 ≤ m+1)->∀ x∈cb[(0:X[m]),rho],
          ∀ y∈cb[(0:X[m]),rho],x≠y->
            ∀ k ≤ j,‖iteratedFDeriv RR k G (x,y)‖ ≤ C/dist x y^(((m+1)-2)+k)))&
    (∀ (lam:RR) (hlam:0 < lam),
        let Sd:=dilatedDomain S lam
        let gd:=dilatedMetric g lam
        let Td:=dilatedProductDistribution S T lam
        let Gd:=dilatedKernel G lam
        C∞[Gd,(offDiagonal (Sd:S[m+1]))]&
        (∀ psi:𝓓(P[Sd],RR),
          Td psi=Td (productTestSwap Sd psi))&
        (∀ psi:𝓓(P[Sd],RR),
          Td (firstMetricNegativeTest Sd gd psi)=
            ∫ x,psi (x,x)*metricDensity gd x ∂vr[(Sd:S[m+1])])&
        (∀ psi:𝓓(P[Sd],RR),
          Td (secondMetricNegativeTest Sd gd psi)=
            ∫ x,psi (x,x)*metricDensity gd x ∂vr[(Sd:S[m+1])])&
        Td.comp (TestFunction.monoCLM RR:
          𝓓(offDiagonalDomain Sd,RR) →L[RR] 𝓓(P[Sd],RR))=
          Distribution.ofFun (offDiagonalDomain Sd)
            (fun p:X[m] × X[m]=>metricDensity gd p.1*Gd p*metricDensity gd p.2)
            (vr[(offDiagonalDomain Sd:Set (X[m] × X[m]))]) ⊤)&
    (3 ≤ m+1->∀ (D:Set (X[m] × X[m])),Bornology.IsBounded D->
      ∀ (delta:RR),0 < delta->(∀ p∈D,delta ≤ dist p.1 p.2)->
        ∀ j:NN,∃ C:RR,0 ≤ C&∀ᶠ lam in nhds (0:RR),0 < lam->
          D<:offDiagonal (dilatedDomain S lam:S[m+1])&
          C∞[(dilatedKernel G lam),D]&
          ∀ p∈D,∀ k ≤ j,‖iteratedFDeriv RR k (dilatedKernel G lam) p‖ ≤ C)
)&
    ∀ a∈(S:S[m+1]),
    ∃ rho>0,cb[a,rho]<:(S:S[m+1])&
      ((m+1=2)->∃ C0:RR,0≤C0&
        ∀ x∈cb[a,rho],∀ q∈cb[a,rho],x≠q->
          |G (x,q)+(2*Real.pi)⁻¹*Real.log (dist x q)|≤C0)&
      ((3≤ m+1)->∃ C0:RR,0≤C0&
        ∀ x∈cb[a,rho],∀ q∈cb[a,rho],x≠q->
          dist x q^((m+1)-2)*
            |G (x,q)-(1/((((m+1)-2:NN):RR)*unitSphereArea (m+1)))/
              (Real.sqrt (metricPair g q (x-q) (x-q)))^((m+1)-2)|≤C0*dist x q)&
      ∀ j:NN,∃ C:RR,0≤C&
        ((m+1=2)->∀ x∈cb[a,rho],∀ q∈cb[a,rho],x≠q->
          ∀ k:NN,0<k->k≤j->‖iteratedFDeriv RR k G (x,q)‖≤C/dist x q^k)&
        ((3≤ m+1)->∀ x∈cb[a,rho],∀ q∈cb[a,rho],x≠q->
          ∀ k≤j,‖iteratedFDeriv RR k G (x,q)‖≤C/dist x q^(((m+1)-2)+k))
def BoundaryGaugeIdentity:Prop:=∀ {m:NN} (hn:2 < m+1) (p:RR) (hp:1 < p) (D:B[m]) (U V:S[m+1]) (hU:IsOpen U) (hV:IsOpen V) (γs γt us ut:r[m]) (hγs:C∞[γs,U]) (hγt:C∞[γt,V]) (hus:C∞[us,U]) (hut:C∞[ut,V]) (hγspos:∀ x∈U,0 < γs x) (hγtpos:∀ x∈V,0 < γt x) (hns:∀ x∈U,∇ us x≠0) (hnt:∀ x∈V,∇ ut x≠0) (heqs:∀ φ:SmoothTest ⟨U ∩ Ω[D],hU.inter o[D].isOpen⟩,(∫ x:X[m],⟪nonlinearFlux p (γs x) (∇ us x),∇ (φ:r[m]) x⟫_RR)=0) (heqt:∀ φ:SmoothTest ⟨V ∩ Ω[D],hV.inter o[D].isOpen⟩,(∫ x:X[m],⟪nonlinearFlux p (γt x) (∇ ut x),∇ (φ:r[m]) x⟫_RR)=0) (F:v[m]) (hF:C∞[F,U]) (hMap:MapsTo F U V) (hInterior:MapsTo F (U ∩ Ω[D]) Ω[D]) (hfix:EqOn F id (U ∩ Γ[D])) (hmetric:EqOn (linearizedMetric p γs (∇ us)) (pullbackMetric (linearizedMetric p γt (∇ ut)) F) (U ∩ Ω[D])) (hDir:EqOn us ut (U ∩ Γ[D])) (hFlux:EqOn (boundaryNonlinearNormalFlux D p γs us) (boundaryNonlinearNormalFlux D p γt ut) (U ∩ Γ[D])) (P:X[m]) (hPU:P∈U) (hP:P∈Γ[D]),∃ W:S[m+1],IsOpen W&P∈W&W<:U&IsConnected (W ∩ Ω[D])&EqOn F id (W ∩ Ω[D])&EqOn us ut (W ∩ Ω[D])&EqOn γs γt (W ∩ Ω[D])
def OverlapGaugeIdentity:Prop:=∀ {n:NN} (hn:2 < n) (p:RR) (hp:1 < p) (Vs Ut:O[n]) (γs γt us ut:R[n]) (hγs:C∞[γs,(Vs:S[n])]) (hγt:C∞[γt,(Ut:S[n])]) (hus:C∞[us,(Vs:S[n])]) (hut:C∞[ut,(Ut:S[n])]) (hγspos:∀ x∈Vs,0 < γs x) (hγtpos:∀ x∈Ut,0 < γt x) (hns:∀ x∈Vs,∇ us x≠0) (hnt:∀ x∈Ut,∇ ut x≠0) (heqs:∀ φ:T[Vs],(∫ x:E[n],⟪nonlinearFlux p (γs x) (∇ us x),∇ (φ:R[n]) x⟫_RR)=0) (heqt:∀ φ:T[Ut],(∫ x:E[n],⟪nonlinearFlux p (γt x) (∇ ut x),∇ (φ:R[n]) x⟫_RR)=0) (F:V[n]) (hF:C∞[F,(Vs:S[n])]) (hMap:MapsTo F (Vs:S[n]) (Ut:S[n])) (hmetric:EqOn (linearizedMetric p γs (∇ us)) (pullbackMetric (linearizedMetric p γt (∇ ut)) F) (Vs:S[n])) (O:S[n]) (hO:IsOpen O) (hOV:O<:Vs) (hFknown:EqOn F id O) (huknown:EqOn us ut O) (P:E[n]) (hPV:P∈Vs) (hPO:P∈closure O),∃ r:RR,0 < r&Metric.ball P r<:Vs&IsConnected (Metric.ball P r)&EqOn F id (Metric.ball P r)&EqOn us ut (Metric.ball P r)&EqOn γs γt (Metric.ball P r)
def jetSingleIndex (n:NN) (i:I[n]):JetIndex n 1:=
  ⟨⟨1,by decide⟩,⟨({i}:Multiset I[n]),by simp⟩⟩
def h1Gradient {n:NN} {Ω:S[n]} (U:Hk n 1 Ω) (x:E[n]):E[n]:=WithLp.toLp 2 (fun i=>hkCoordinate U (jetSingleIndex n i) x)
local notation "dg[" A "]"=>h1Gradient A
def H01 {n:NN} (Ω:O[n]):={U:Hk n 1 (Ω:S[n]) // HasZeroTrace Ω 2 (hkBase U) (dg[U])}
def h01Base {n:NN} {Ω:O[n]} (U:H01 Ω):R[n]:=hkBase U.val
def h01Gradient {n:NN} {Ω:O[n]} (U:H01 Ω):V[n]:=dg[U.val]
def IsWeightedCorrection {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a:V[n]) (w:R[n]) (h:V[n]):Prop:=if p<2 then MemW1p Ω 2 w h&HasZeroTrace Ω 2 w h&(∀ᵐ x ∂μ[Ω],a x=0->h x=0)&it[(fun x=>γ x * ‖a x‖ ^ (p-2) * ‖h x‖ ^ 2),(μ[Ω])] else MemW1p Ω p w h&HasZeroTrace Ω p w h
def weightedGradientRange {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a:V[n]):Set (Lp E[n] 2 (μ[Ω])):={z | ∃ (w:R[n]) (h:V[n]),IsWeightedCorrection Ω p γ a w h&(z:V[n]) =ᵐ[μ[Ω] ] fun x=>LS[p,(γ x),(a x),(h x)]}
def weightedGradientSpace {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a:V[n]):Submodule RR (Lp E[n] 2 (μ[Ω])):=(Submodule.span RR (weightedGradientRange Ω p γ a)).topologicalClosure
local notation "M[" U "," p "," w "," a "]"=>weightedGradientSpace U p w a
def weightedAffineClass {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a hH:V[n]):Set (Lp E[n] 2 (μ[Ω])):={z | ∃ G:Lp E[n] 2 (μ[Ω]),(G:V[n]) =ᵐ[μ[Ω] ] (fun x=>LS[p,(γ x),(a x),(hH x)])&z-G∈M[Ω,p,γ,a]}
def IsWeightedAffineMinimizer {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a hH:V[n]) (r:Lp E[n] 2 (μ[Ω])):Prop:=r∈weightedAffineClass Ω p γ a hH&∀ z∈weightedAffineClass Ω p γ a hH,‖r‖^2≤‖z‖^2&(‖z‖^2=‖r‖^2 ↔ z=r)
def boundarySurfaceMeasure {n:NN} (D:D[n]):Measure E[n]:=(Measure.euclideanHausdorffMeasure (n-1)).restrict (Γ[D])
local notation "σ[" A "]"=>boundarySurfaceMeasure A
def localH12Difference {m:NN} (f:R[m]) (z:E[m] × E[m]):RR:=(‖z.1-z.2‖ ^ ((m:RR)/2+(1-1/(2:RR))))⁻¹ * (f z.1-f z.2)
def MemLocalH12 {m:NN} (f:R[m]):Prop:=MemLp f 2 (volume:Measure E[m])&MemLp (localH12Difference f) 2 ((volume:Measure E[m]).prod volume)
def localH12Norm {m:NN} (f:R[m]):RR:=(eLpNorm f 2 (volume:Measure E[m])).toReal + (eLpNorm (localH12Difference f) 2 ((volume:Measure E[m]).prod volume)).toReal
def MemBoundaryH12 {m:NN} (D:B[m]) (f:bd[D]):Prop:=MemLp (ZE[D,f]) 2 (σ[D])&∀ (A:At[D]) (i:I[A.N]),MemLocalH12 (boundaryLocalizedCoordinate D A f i)
local notation "BH[" A "," B "]"=>MemBoundaryH12 A B
def boundaryH12AtlasNorm {m:NN} (D:B[m]) (A:At[D]) (f:bd[D]):RR:=(eLpNorm (ZE[D,f]) 2 (σ[D])).toReal + ∑ i:I[A.N],localH12Norm (boundaryLocalizedCoordinate D A f i)
def IsBoundedSymmetricBoundaryH12Form {m:NN} (D:B[m]) (A:At[D]) (B:(bd[D])-> (bd[D])->RR):Prop:= (∀ f g,BH[D,f]->BH[D,g]->B f g=B g f)& (∀ f g h,BH[D,f]->BH[D,g]->BH[D,h]-> B (f+g) h=B f h+B g h&B h (f+g)=B h f+B h g)& (∀ c:RR,∀ f g,BH[D,f]->BH[D,g]-> B (c • f) g=c*B f g&B f (c • g)=c*B f g)& (∀ f f' g g',BH[D,f]->BH[D,f']-> BH[D,g]->BH[D,g']-> ZE[D,f] =ᵐ[σ[D] ] ZE[D,f']-> ZE[D,g] =ᵐ[σ[D] ] ZE[D,g']-> B f g=B f' g')& ∃ C:RR,0≤C&∀ f g,BH[D,f]->BH[D,g]-> |B f g|≤C*boundaryH12AtlasNorm D A f*boundaryH12AtlasNorm D A g
def weightedBoundaryCost {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a hH:V[n]):RR:=sInf {q:RR | ∃ z∈weightedAffineClass Ω p γ a hH,q=‖z‖^2}
def IsWeightedBoundaryForm {m:NN} (D:B[m]) (p:RR) (γ:r[m]) (a:v[m]) (η:r[m]) (B:(bd[D])->(bd[D])->RR):Prop:=C∞[η]&(∃ A:At[D],IsBoundedSymmetricBoundaryH12Form D A B)&(∀ f,BH[D,f]->0 ≤ B f f)&∃ (χ:r[m]) (V:S[m+1]),C∞[χ]&cs[χ]&IsOpen V&Γ[D]∩tsupport η<:V&(∀ x∈V,χ x=1)&(∀ x∈Cl[D]∩tsupport χ,a x≠0)&∀ H:T[(⊤:O[m+1])],B (fun x=>H x.val) (fun x=>H x.val)=weightedBoundaryCost o[D] p γ a (∇ (fun x=>χ x*η x*H x))
def IsBoundedHkMap {X:Type} [NormedAddCommGroup X] [NormedSpace RR X] {n k:NN} (Ω:S[n]) (I:X->Hk n k Ω):Prop:=(∀ x y,(I (x+y)).val=(I x).val+(I y).val)&(∀ c:RR,∀ x,(I (c • x)).val=c • (I x).val)&∃ C:RR,0 ≤ C&∀ x,hkNorm (I x) ≤ C*‖x‖
def IsSingularWeightedSourceSolution {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a:V[n]) (F:Lp RR 2 (μ[Ω])) (U:H01 Ω):Prop:=IsWeightedCorrection Ω p γ a (h01Base U) (h01Gradient U)&∀ V:H01 Ω,IsWeightedCorrection Ω p γ a (h01Base V) (h01Gradient V)->it[(fun x=>⟪h01Gradient U x,fluxDerivative p (γ x) (a x) (h01Gradient V x)⟫_RR),(μ[Ω])]&it[(fun x=>F x*h01Base V x),(μ[Ω])]&(∫ x,⟪h01Gradient U x,fluxDerivative p (γ x) (a x) (h01Gradient V x)⟫_RR ∂μ[Ω])=∫ x,F x*h01Base V x ∂μ[Ω]
def IsDirichletMatrixKernel {n:NN} (Ω:O[n]) (A:A[n]) (G:K[n]):Prop:=MatrixKernelProperties Ω A G (kernelDistribution Ω G)&∀ φ:T[Ω],∃ U:H01 Ω,IsMatrixWeakSolution Ω A φ (h01Base U) (h01Gradient U)&(∀ V:H01 Ω,IsMatrixWeakSolution Ω A φ (h01Base V) (h01Gradient V)->V=U)&∀ᵐ x ∂μ[Ω],it[(fun y=>G (x,y)*φ y),(μ[Ω])]&h01Base U x=∫ y,G (x,y)*φ y ∂μ[Ω]
def HasFullWeightedBoundaryVariation {m:NN} (D:B[m]) (p:RR) (γ f0:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR):Prop:=(∀ A:At[D],IsBoundedSymmetricBoundaryH12Form D A B)&(∀ f,BH[D,f]->0 ≤ B f f)&∀ K:T[(⊤:O[m+1])],(∀ (H:r[m]) (hH:v[m]),MemW1p o[D] p H hH->ST[o[D],p,H,K.toFun,hH,(∇ K.toFun)]->Tendsto (reducedEnergyQuotient o[D] p γ f0 (∇ f0) H hH) (𝓝[≠] 0) (𝓝 (B (fun x=>K x.val) (fun x=>K x.val))))&∃ r:Lp X[m] 2 (μ[o[D] ]),IsWeightedAffineMinimizer o[D] p γ a (∇ K.toFun) r&B (fun x=>K x.val) (fun x=>K x.val)=‖r‖^2&B (fun x=>K x.val) (fun x=>K x.val)=weightedBoundaryCost o[D] p γ a (∇ K.toFun)&∀ U:Hk (m+1) 1 Ω[D],ST[o[D],2,(hkBase U),K.toFun,(dg[U]),(∇ K.toFun)]-> IsWeightedAffineMinimizer o[D] p γ a (dg[U]) r&∀ L:T[(⊤:O[m+1])],∀ V:Hk (m+1) 1 Ω[D],ST[o[D],2,(hkBase V),L.toFun,(dg[V]),(∇ L.toFun)]->it[(fun x=>⟪r x,LS[p,(γ x),(a x),(dg[V] x)]⟫_RR),(μ[o[D] ])]&B (fun x=>K x.val) (fun x=>L x.val)=∫ x,⟪r x,LS[p,(γ x),(a x),(dg[V] x)]⟫_RR ∂μ[o[D] ]
def singularAffineEnergy {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a h:V[n]) (W:H01 Ω):RR:=∫ x,⟪h x+h01Gradient W x,fluxDerivative p (γ x) (a x) (h x+h01Gradient W x)⟫_RR ∂μ[Ω]
def HasFiniteWeightedGradient {n:NN} (Ω:O[n]) (p:RR) (γ:R[n]) (a h:V[n]):Prop:=(∀ᵐ x ∂μ[Ω],a x=0->h x=0)&it[(fun x=>γ x*‖a x‖^(p-2)*‖h x‖^2),(μ[Ω])]
def HasLocalizedSingularBoundaryVariation {m:NN} (D:B[m]) (p:RR) (γ f0:r[m]) (a:v[m]) (O:S[m+1]) (η:r[m]) (B:(bd[D])->(bd[D])->RR):Prop:=(∀ A:At[D],IsBoundedSymmetricBoundaryH12Form D A B)&(∀ f,BH[D,f]->0 ≤ B f f)&∀ K:T[(⊤:O[m+1])],(∀ (H:r[m]) (hH:v[m]),MemW1p o[D] p H hH->ST[o[D],p,H,(fun x=>η x*K x),hH,(∇ (fun x=>η x*K x))]-> Tendsto (reducedEnergyQuotient o[D] p γ f0 (∇ f0) H hH) (𝓝[≠] 0) (𝓝 (B (fun x=>K x.val) (fun x=>K x.val))))&∀ φ:T[(⊤:O[m+1])],tsupport φ.toFun<:O->EqOn φ.toFun (fun x=>η x*K x) (Γ[D])->∃ (r:Lp X[m] 2 (μ[o[D] ])) (W:H01 o[D]),IsWeightedAffineMinimizer o[D] p γ a (∇ φ.toFun) r&IsWeightedCorrection o[D] p γ a (h01Base W) (h01Gradient W)&(r:v[m]) =ᵐ[μ[o[D] ] ] (fun x=>LS[p,(γ x),(a x),(∇ φ.toFun x+h01Gradient W x)])&B (fun x=>K x.val) (fun x=>K x.val)=‖r‖^2&B (fun x=>K x.val) (fun x=>K x.val)=weightedBoundaryCost o[D] p γ a (∇ φ.toFun)&B (fun x=>K x.val) (fun x=>K x.val)=singularAffineEnergy o[D] p γ a (∇ φ.toFun) W&(∀ Y:H01 o[D],IsWeightedCorrection o[D] p γ a (h01Base Y) (h01Gradient Y)->B (fun x=>K x.val) (fun x=>K x.val) ≤ singularAffineEnergy o[D] p γ a (∇ φ.toFun) Y&(singularAffineEnergy o[D] p γ a (∇ φ.toFun) Y=B (fun x=>K x.val) (fun x=>K x.val) ↔ Y=W))&(∀ U:Hk (m+1) 1 Ω[D],ST[o[D],2,(hkBase U),φ.toFun,(dg[U]),(∇ φ.toFun)]->HasFiniteWeightedGradient o[D] p γ a (dg[U])->IsWeightedAffineMinimizer o[D] p γ a (dg[U]) r)&∀ (L ψ :T[(⊤:O[m+1])]),tsupport ψ.toFun<:O->EqOn ψ.toFun (fun x=>η x*L x) (Γ[D])->∀ V:Hk (m+1) 1 Ω[D],ST[o[D],2,(hkBase V),ψ.toFun,(dg[V]),(∇ ψ.toFun)]->HasFiniteWeightedGradient o[D] p γ a (dg[V])->it[(fun x=>⟪r x,LS[p,(γ x),(a x),(dg[V] x)]⟫_RR),(μ[o[D] ])]&B (fun x=>K x.val) (fun x=>L x.val)=∫ x,⟪r x,LS[p,(γ x),(a x),(dg[V] x)]⟫_RR ∂μ[o[D] ]
def VariationalBackground {m:NN} (D:B[m]) (p:RR) (γ f0 u:r[m]) (a0:v[m]) (w:r[m]):Prop:=ContDiff RR 1 w&cs[w]&WS[o[D],p,γ,w,(∇ w)]&EqOn w f0 (Γ[D])&w=ᵐ[μ[o[D] ] ]u&∇ w=ᵐ[μ[o[D] ] ]a0&C∞[w,(Cl[D]∩{x | ∇ w x≠0})]
def HasWholeSingularBoundaryVariation {m:NN} (D:B[m]) (p:RR) (γ f0 w:r[m]):Prop:=∃ (O V:S[m+1]) (δ:RR) (η:T[(⊤:O[m+1])]) (B:(bd[D])->(bd[D])->RR),IsOpen O&IsOpen V&Γ[D]<:V&V<:O&0 < δ&(∀ x∈Ω[D]∩O,δ≤‖∇ w x‖)&tsupport η.toFun<:O&(∀ x∈V,η x=1)&HasLocalizedSingularBoundaryVariation D p γ f0 (∇ w) O η.toFun B&∀ K:T[(⊤:O[m+1])],∀ (H:r[m]) (hH:v[m]), MemW1p o[D] p H hH->ST[o[D],p,H,K.toFun,hH,(∇ K.toFun)]->Tendsto (reducedEnergyQuotient o[D] p γ f0 (∇ f0) H hH) (𝓝[≠] 0) (𝓝 (B (fun x=>K x.val) (fun x=>K x.val)))
def SecondVariation:Prop:=(∀ {m:NN} (D:B[m]) (f:bd[D]),SmoothBoundaryFunction D f ↔ ∃ K:T[(⊤:O[m+1])],∀ P:Γ[D],K P=f P)&∀ {m:NN} (D:B[m]) (_hn:2 ≤ m+1) (p:RR) (_hp:1 < p) (_hne:p≠2) (γ:r[m]) (_hγ:PW[o[D],γ]) (f:bd[D]),SmoothBoundaryFunction D f->∃ f0:T[(⊤:O[m+1])],(∀ P:Γ[D],f0 P=f P)&∀ (u:r[m]) (a0:v[m]),WS[o[D],p,γ,u,a0]-> ST[o[D],p,u,f0.toFun,a0,(∇ f0.toFun)]->∃ w:r[m],VariationalBackground D p γ f0.toFun u a0 w&(∀ P:Γ[D],w P=f P)&if 2 < p then ∃ B:(bd[D])->(bd[D])->RR,HasFullWeightedBoundaryVariation D p γ f0.toFun (∇ w) B else (∀ (O:S[m+1]),IsOpen O->∀ δ:RR,0 < δ->(∀ x∈Ω[D]∩O,δ≤‖∇ w x‖)->∀ η:T[(⊤:O[m+1])],tsupport η.toFun∩Γ[D]<:O->∃ B:(bd[D])->(bd[D])->RR, HasLocalizedSingularBoundaryVariation D p γ f0.toFun (∇ w) O η.toFun B)&((∀ P∈Γ[D],∇ w P≠0)->HasWholeSingularBoundaryVariation D p γ f0.toFun w)
def surfaceMeasureOn {n:NN} (Ω:O[n]):Measure E[n]:=(Measure.euclideanHausdorffMeasure (n-1)).restrict (frontier (Ω:S[n]))
def IsSurfaceH1Trace {n:NN} (Ω:O[n]) (T:Hk n 1 (Ω:S[n])→Lp RR 2 (surfaceMeasureOn Ω)):Prop:=(∀ U V W:Hk n 1 (Ω:S[n]),W.val=U.val+V.val->T W=T U+T V)&(∀ c:RR,∀ U W:Hk n 1 (Ω:S[n]),W.val=c • U.val->T W=c • T U)&(∃ C:RR,0≤C&∀ U,‖T U‖≤C*hkNorm U)&∀ (φ:T[(⊤:O[n])]) (U:Hk n 1 (Ω:S[n])),hkBase U=ᵐ[μ[Ω] ] φ.toFun->(T U:R[n])=ᵐ[surfaceMeasureOn Ω] φ.toFun
def IsMatrixBoundaryForm {m:NN} (D:B[m]) (A:A[(m+1)]) (B:(bd[D])->(bd[D])->RR):Prop:=(∀ atlas:At[D],IsBoundedSymmetricBoundaryH12Form D atlas B)&∃ T:Hk (m+1) 1 Ω[D]->Lp RR 2 (surfaceMeasureOn o[D]),IsSurfaceH1Trace o[D] T&∀ f,BH[D,f]->∃ U:Hk (m+1) 1 Ω[D],(T U:r[m])=ᵐ[σ[D] ] ZE[D,f]&IsMatrixWeakSolution o[D] A (fun _=>0) (hkBase U) (dg[U])&(∀ V:Hk (m+1) 1 Ω[D],(T V:r[m])=ᵐ[σ[D] ] ZE[D,f]->IsMatrixWeakSolution o[D] A (fun _=>0) (hkBase V) (dg[V])->V=U)&∀ g,BH[D,g]->∀ V:Hk (m+1) 1 Ω[D],(T V:r[m])=ᵐ[σ[D] ] ZE[D,g]->it[(matrixPairDensity A (dg[U]) (dg[V])),(μ[o[D] ])]&B f g=∫ x,matrixPairDensity A (dg[U]) (dg[V]) x ∂μ[o[D] ]
def HasNoncriticalHilbertReduction {m:NN} (D:B[m]) (p:RR) (γ:r[m]) (a:v[m]):Prop:=(2<p->∀ z:Lp X[m] 2 (μ[o[D] ]),z∈M[o[D],p,γ,a] ↔ ∃ U:H01 o[D],(z:v[m]) =ᵐ[μ[o[D] ] ] fun x=>LS[p,(γ x),(a x),(h01Gradient U x)])&(p<2->∀ (w:r[m]) (h:v[m]),IsWeightedCorrection o[D] p γ a w h ↔ MemW1p o[D] 2 w h&HasZeroTrace o[D] 2 w h)
def IsNoncriticalPrecedingBoundaryForm {m:NN} (D:B[m]) (p:RR) (γ f0:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR):Prop:=IsWeightedBoundaryForm D p γ a (fun _=>1) B∨(2<p&HasFullWeightedBoundaryVariation D p γ f0 a B)∨(p<2&∃ (O:S[m+1]) (η:T[(⊤:O[m+1])]),IsOpen O&tsupport η.toFun∩Γ[D]<:O&EqOn η.toFun (fun _=>1) (Γ[D])&HasLocalizedSingularBoundaryVariation D p γ f0 a O η.toFun B)
def NoncriticalBoundaryReduction:Prop:=∀ {m:NN} (D:B[m]) (_hn:2 ≤ m+1) (p:RR) (_hp:1<p) (_hne:p≠2) (γ:r[m]) (_hγ:PW[o[D],γ]) (f0:r[m]) (_hf0:C∞[f0]) (u:r[m]) (a:v[m]),WS[o[D],p,γ,u,a]->ST[o[D],p,u,f0,a,(∇ f0)]->ContinuousOn a (Cl[D])->(∀ x∈Cl[D],a x≠0)->∃ (Ψ:r[m]) (A:A[(m+1)]),C∞[Ψ]&cs[Ψ]&EqOn Ψ f0 (Γ[D])& Ψ=ᵐ[μ[o[D] ] ]u&∇ Ψ=ᵐ[μ[o[D] ] ]a&EqOn (∇ Ψ) a (Cl[D])&WS[o[D],p,γ,Ψ,(∇ Ψ)]&ST[o[D],p,Ψ,f0,(∇ Ψ),(∇ f0)]&SPD[univ,A]&EqOn A (linearizedConductivity p γ a) (Cl[D])&HasNoncriticalHilbertReduction D p γ a&(∃ B,IsMatrixBoundaryForm D A B)&∀ B,IsNoncriticalPrecedingBoundaryForm D p γ f0 a B->∀ A':A[(m+1)],SPD[univ,A']->EqOn A' (linearizedConductivity p γ a) Ω[D] ->IsMatrixBoundaryForm D A' B
def IsWeightedLocalReadout {n:NN} (D:D[n]) (p:RR) (γ:R[n]) (a:V[n]) (V:S[n]) (I:M[o[D],p,γ,a]->Hk n 1 V):Prop:=IsBoundedHkMap V I&∀ (φ:T[o[D] ]) (z:M[o[D],p,γ,a]),((z.val:Lp E[n] 2 (μ[o[D] ])):V[n]) =ᵐ[μ[o[D] ] ] (fun x=>LS[p,(γ x),(a x),(∇ φ.toFun x)])->hkBase (I z) =ᵐ[vr[V] ] φ.toFun&dg[(I z)] =ᵐ[vr[V] ] ∇ φ.toFun
def IsLocalMatrixSource {n:NN} (V:O[n]) (A:A[n]) (F:R[n]) (U:Hk n 1 (V:S[n])):Prop:=∀ φ:T[V],it[(matrixPairDensity A (dg[U]) (∇ φ.toFun)),(μ[V])]&it[(fun x=>F x*φ x),(μ[V])]&(∫ x,matrixPairDensity A (dg[U]) (∇ φ.toFun) x ∂μ[V])=∫ x,F x*φ x ∂μ[V]
def HasSmallRoomDirichletComparison {n:NN} (R:O[n]) (A:A[n]) (G:K[n]):Prop:=∀ W:O[n],closure (W:S[n])<:R->∃ (GB H:K[n]),IsDirichletMatrixKernel W A GB&C∞[H,((W:S[n]) ×ˢ (W:S[n]))]&(∀ x∈W,∀ y∈W,x≠y->G (x,y)-GB (x,y)=H (x,y))&kernelDistribution W G=kernelDistribution W GB+kernelDistribution W H
def HasSuperquadraticGreenSource {n:NN} (D:D[n]) (p:RR) (γ:R[n]) (a:V[n]) (R:O[n]) (G:K[n]):Prop:=∃ T:∀ K:S[n],IsCompact K->K<:R->Lp RR 2 (μ[o[D] ]) →L[RR] M[o[D],p,γ,a],(∀ (K:S[n]) (hK:IsCompact K) (hKR:K<:R) (F:Lp RR 2 (μ[o[D] ])),(∀ᵐ x ∂μ[o[D] ],x∉K->F x=0)->(∀ φ:T[o[D] ],it[(fun x=>⟪(T K hK hKR F).val x,LS[p,(γ x),(a x),(∇ φ.toFun x)]⟫_RR),(μ[o[D] ])]&(∫ x,⟪(T K hK hKR F).val x,LS[p,(γ x),(a x),(∇ φ.toFun x)]⟫_RR ∂μ[o[D] ])=∫ x,F x*φ x ∂μ[o[D] ])&∀ z:M[o[D],p,γ,a],(∀ φ:T[o[D] ],(∫ x,⟪z.val x,LS[p,(γ x),(a x),(∇ φ.toFun x)]⟫_RR ∂μ[o[D] ])=∫ x,F x*φ x ∂μ[o[D] ])->z=T K hK hKR F)&(∀ (K L:S[n]) (hK:IsCompact K) (hL:IsCompact L) (hKR:K<:R) (hLR:L<:R),∃ (V:O[n]) (I :M[o[D],p,γ,a]->Hk n 1 (V:S[n])),K∪L<:V&closure (V:S[n])<:R&IsWeightedLocalReadout D p γ a (V:S[n]) I&∀ F:Lp RR 2 (μ[o[D] ]),(∀ᵐ x ∂μ[o[D] ],x∉K->F x=0)->IsLocalMatrixSource V (linearizedConductivity p γ a) F (I (T K hK hKR F))&(∀ᵐ x ∂μ[V],it[(fun y=>G (x,y)*F y),(μ[o[D] ])]&hkBase (I (T K hK hKR F)) x=∫ y,G (x,y)*F y ∂μ[o[D] ])&∀ z: M[o[D],p,γ,a],it[(fun x=>F x*hkBase (I z) x),(μ[o[D] ])]&⟪T K hK hKR F,z⟫_RR=∫ x,F x*hkBase (I z) x ∂μ[o[D] ])
def HasSingularGreenSource {n:NN} (D:D[n]) (p:RR) (γ:R[n]) (a:V[n]) (R:O[n]) (G:K[n]):Prop:=∃ S:Lp RR 2 (μ[o[D] ])->H01 o[D],IsBoundedHkMap Ω[D] (fun F=>(S F).val)&(∀ F:Lp RR 2 (μ[o[D] ]),IsSingularWeightedSourceSolution o[D] p γ a F (S F)&∀ U:H01 o[D],IsSingularWeightedSourceSolution o[D] p γ a F U->U=S F)&∀ (K:S[n]) (hK:IsCompact K) (hKR:K<:R) (F:Lp RR 2 (μ[o[D] ])),(∀ᵐ x ∂μ[o[D] ],x∉K->F x=0)->∀ᵐ x ∂μ[R],it[(fun y=>G (x,y)*F y),(μ[o[D] ])]&h01Base (S F) x=∫ y,G (x,y)*F y ∂μ[o[D] ]
def WeightedGreenSourceProperties {n:NN} (D:D[n]) (p:RR) (γ:R[n]) (a:V[n]) (Γ:S[n]):Prop:=∃ (R:O[n]) (G:K[n]),(R:S[n])=boundaryJoinedRegular Ω[D] a Γ&MatrixKernelProperties R (linearizedConductivity p γ a) G (kernelDistribution R G)&HasSmallRoomDirichletComparison R (linearizedConductivity p γ a) G&if 2<p then HasSuperquadraticGreenSource D p γ a R G else HasSingularGreenSource D p γ a R G
def WeightedGreenSource:Prop:=∀ {m:NN} (D:B[m]),2 ≤ m+1->∀ (p:RR),1<p->p≠2->∀ (γ f0 u:r[m]) (a:v[m]),PW[o[D],γ]->C∞[f0]->WS[o[D],p,γ,u,a]->ST[o[D],p,u,f0,a,(∇ f0)]->ContinuousOn a (Cl[D])->∀ Γ:S[m+1],Γ<:Γ[D]->(∀ P∈Γ,a P≠0)->WeightedGreenSourceProperties D p γ a Γ
def cutoffBoundaryValue {m:NN} (D:B[m]) (theta:r[m]) (f:bd[D]):bd[D]:=fun x=>theta x.val*f x
local notation "CB[" A "," B "," C "]"=>cutoffBoundaryValue A B C
def boundaryKernelReading {m:NN} (D:B[m]) (K:k[m]) (f:bd[D]) (x:X[m]):RR:=∫ y,K (x,y)*ZE[D,f] y ∂σ[D]
def HasSmoothBoundaryKernelDifference {m:NN} (D:B[m]) (B Bbar:(bd[D])->(bd[D])->RR) (theta:r[m]) (K:k[m]):Prop:=C∞[K]&cs[K]&(∀ f,BH[D,f]->BH[D,(CB[D,theta,f])])&(∀ f,BH[D,f]->∀ x,it[(fun y=>K (x,y)*ZE[D,f] y),(σ[D])])&(∀ f g,BH[D,f]->BH[D,g]->it[(fun x=>ZE[D,f] x*boundaryKernelReading D K g x),(σ[D])]&B (CB[D,theta,f]) (CB[D,theta,g])- Bbar (CB[D,theta,f]) (CB[D,theta,g])=∫ x,ZE[D,f] x*boundaryKernelReading D K g x ∂σ[D])&∀ f,BH[D,f]->∃ u:r[m],C∞[u]&∀ g,BH[D,g]->it[(fun x=>u x*ZE[D,g] x),(σ[D])]&B (CB[D,theta,f]) (CB[D,theta,g])- Bbar (CB[D,theta,f]) (CB[D,theta,g])=∫ x,u x*ZE[D,g] x ∂σ[D]
def classicalMixedJet {m:NN} (j l:NN) (a:E[m]->Z[m]) (y ξ:E[m]):=iteratedFDeriv RR j (fun y'=>iteratedFDeriv RR l (a y') ξ) y
structure CompactClassicalSymbol {m:NN} (U K:S[m])
    (order:ℤ) (a:E[m]->Z[m]) where
  smooth:C∞[(Function.uncurry a),(U ×ˢ univ)]
  cutoff:R[m]
  cutoffSmooth:C∞[cutoff]
  cutoffZero:∀ ξ,‖ξ‖ ≤ 1->cutoff ξ=0
  cutoffOne:∀ ξ,2 ≤ ‖ξ‖->cutoff ξ=1
  coefficient:NN->E[m]->Z[m]
  coefficientSmooth:∀ k,C∞[(Function.uncurry (coefficient k)),(U ×ˢ {0}ᶜ)]
  homogeneous:∀ k y,y∈U->∀ ξ,ξ≠0->∀ r:RR,0 < r->
    coefficient k y (r • ξ)=(r^((order:RR)-k)) • coefficient k y ξ
  remainder:∀ N j l:NN,∃ C:RR,0 < C&∀ y∈K,∀ ξ:E[m],
    ‖classicalMixedJet j l
      (fun y ξ=>a y ξ-cutoff ξ • ∑ k∈Finset.range N,coefficient k y ξ) y ξ‖ ≤
      C*(1+‖ξ‖)^((order:RR)-N-l)
def IsSmoothingSymbol {m:NN} (a:E[m] × E[m]->ℂ):Prop:=C∞[a]&∀ j l N:NN,∃ C:RR,0 < C&∀ y ξ:E[m],(1+‖ξ‖)^N* ‖iteratedFDeriv RR l (fun ζ:E[m]=>iteratedFDeriv RR j (fun v:E[m]=>a (v,ζ)) y) ξ‖ ≤ C
def symbolQuantization {m:NN} (a:E[m]->Z[m]) (f:𝓢(E[m],ℂ)) (y:E[m]):ℂ:=∫ ξ:E[m],Complex.exp (Complex.I*(⟪ξ,(2*Real.pi) • y⟫_RR:ℂ))* a y ((2*Real.pi) • ξ)*(𝓕 f) ξ
def firstNormalEmbedding {m:NN} (q:E[m] × RR):X[m]:=WithLp.toLp 2 (Fin.cons q.2 (fun i:I[m]=>q.1 i))
local notation "FN[" A "]"=>firstNormalEmbedding A
def firstNormalTangential {m:NN} (x:X[m]):E[m]:=WithLp.toLp 2 (fun i:I[m]=>x i.succ)
def compactSchwartzBoundaryLift {m:NN} (E:OpenPartialHomeomorph X[m] X[m]) (zeta:Z[m]) (eta:RR->RR) (f:𝓢(E[m],ℂ)) (x:X[m]):ℂ:=E.target.indicator (fun y=>(eta (E.symm y 0):ℂ)* zeta (firstNormalTangential (E.symm y))) x * f (firstNormalTangential (E.symm x))
def boundaryChartParametrization {m:NN} (D:B[m]) (A:At[D]) (i:I[A.N]) (y:E[m]):X[m]:=(A.chart i).symm (boundaryFlatEmbedding y)
def boundaryChartParameterDomain {m:NN} (D:B[m]) (A:At[D]) (i:I[A.N]):S[m]:={y | boundaryFlatEmbedding y∈(A.chart i).target}
def boundaryChartSurfaceJacobian {m:NN} (D:B[m]) (A:At[D]) (i:I[A.N]) (y:E[m]):RR:=(fderiv RR (boundaryChartParametrization D A i) y).toLinearMap.normDet
def FormLocalChartQuantization {m:NN} (D:B[m]) (B:(bd[D])->(bd[D])->RR) (E:OpenPartialHomeomorph X[m] X[m]) (zeta:Z[m]) (eta:RR->RR) (A:At[D]) (i:I[A.N]) (rho0:R[m]) (s:E[m]->Z[m]):Prop:=∀ f:𝓢(E[m],ℂ),∃ Ur Ui:Hk (m+1) 1 Ω[D],(hkBase Ur =ᵐ[μ[o[D] ] ] fun x=>(compactSchwartzBoundaryLift E zeta eta f x).re)&(hkBase Ui =ᵐ[μ[o[D] ] ] fun x=> (compactSchwartzBoundaryLift E zeta eta f x).im)&∀ rho:R[m],C∞[rho]->cs[rho]->tsupport rho<:boundaryChartParameterDomain D A i->(∀ y∈tsupport rho,rho0 y=1)->∃ chi:T[(⊤:O[m+1])],tsupport chi.toFun<:(A.chart i).source&(∀ y∈boundaryChartParameterDomain D A i,chi (boundaryChartParametrization D A i y)=rho y)&((B (fun P=>(compactSchwartzBoundaryLift E zeta eta f P.val).re) (fun P=>chi P.val):RR):ℂ)+ Complex.I*(B (fun P=>(compactSchwartzBoundaryLift E zeta eta f P.val).im) (fun P=>chi P.val):RR)=∫ y:E[m],((rho y*boundaryChartSurfaceJacobian D A i y:RR):ℂ)* symbolQuantization s f y #print axioms FormLocalChartQuantization
def CommonClassicalBoundarySymbolAtPoint {m:NN} (D:B[m]) (B Bbar:(bd[D])->(bd[D])->RR) (P:X[m]) (O:S[m+1]):Prop:=∃ (E:OpenPartialHomeomorph X[m] X[m]) (q:X[m]) (A:At[D]) (i:I[A.N]),C∞[E]&C∞[E.symm]&Bornology.IsBounded E.source&(∀ z∈E.source,E z∈Ω[D] ↔ 0<z 0)&q∈E.source&E q=P&P∈E.target&E.target<:O&q 0=0&(A.chart i).source=E.target&(∀ y,boundaryChartParametrization D A i y=E (FN[(y,0)]))&boundaryChartParameterDomain D A i={y | FN[(y,0)]∈E.source}&∀ (Y:S[m]),IsCompact Y->Y<:{y | FN[(y,0)]∈E.source}->∃ (sigma:R[m]) (V:S[m]) (eta:ContDiffBump (0:RR)) (s sbar:E[m]->Z[m]) (r:E[m] × E[m]->ℂ),C∞[sigma]&cs[sigma]&tsupport sigma<:{y | FN[(y,0)]∈E.source}&IsOpen V&Y<:V&V<:{y | FN[(y,0)]∈E.source}&(∀ y∈V,sigma y=1)&tsupport (fun y=>(sigma y:ℂ)) ×ˢ Icc (-eta.rOut) eta.rOut<:firstNormalEmbedding ⁻¹' E.source&IsSmoothingSymbol r&(∀ y nu,s y nu=sbar y nu+r (y,(2*Real.pi)⁻¹ • nu))&FormLocalChartQuantization D B E (fun y=>(sigma y:ℂ)) eta A i sigma s&FormLocalChartQuantization D Bbar E (fun y=>(sigma y:ℂ)) eta A i sigma sbar&(∀ Z:S[m],IsCompact Z ->Z<:{y | FN[(y,0)]∈E.source}->∃ (H:CompactClassicalSymbol {y | FN[(y,0)]∈E.source} Z 1 s) (Hbar:CompactClassicalSymbol {y | FN[(y,0)]∈E.source} Z 1 sbar),H.coefficient=Hbar.coefficient)&∀ f:𝓢(E[m],ℂ),C∞[(symbolQuantization s f),{y | FN[(y,0)]∈E.source}]&C∞[(symbolQuantization sbar f),{y | FN[(y,0)]∈E.source}]&∀ y∈{y | FN[(y,0)]∈E.source},Integrable (fun xi:E[m]=>Complex.exp (Complex.I*(⟪xi,(2*Real.pi) • y⟫_RR:ℂ))* s y ((2*Real.pi) • xi)*(𝓕 f) xi)&Integrable (fun xi:E[m]=>Complex.exp (Complex.I*(⟪xi,(2*Real.pi) • y⟫_RR:ℂ))* sbar y ((2*Real.pi) • xi)*(𝓕 f) xi)
def HasClassicalBoundaryComparison {m:NN} (D:B[m]) (p:RR) (gamma:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR) (O:S[m+1]) (eta0:r[m]):Prop:=∀ (A:A[(m+1)]),SPD[Set.univ,A]->∀ U:S[m+1],IsOpen U->EqOn A (linearizedConductivity p gamma a) (Ω[D]∩U)->∃ Bbar:(bd[D])->(bd[D])->RR,IsMatrixBoundaryForm D A Bbar&∀ theta:T[(⊤:O[m+1])],Γ[D]∩tsupport theta.toFun<:U∩O->(∀ x∈Γ[D]∩tsupport theta.toFun,a x≠0)->(∀ x∈Γ[D]∩tsupport theta.toFun,eta0 x=1)->∃ (K:k[m]),C∞[K]&cs[K]&HasSmoothBoundaryKernelDifference D B Bbar theta.toFun K&∀ (P:X[m]),P∈Γ[D]->∀ W:S[m+1],IsOpen W->P∈W->W<:U∩O->(∀ x∈Γ[D]∩W,theta x=1)->CommonClassicalBoundarySymbolAtPoint D B Bbar P W
def BoundarySymbolInRegularCollar:Prop:=∀ {m:NN} (D:B[m]) (_hn:2 ≤ m+1) (p:RR) (_hp:1 < p) (_hne:p≠2) (gamma:r[m]) (_hgamma:PW[o[D],gamma]) (f:bd[D]),SmoothBoundaryFunction D f->∃ f0:T[(⊤:O[m+1])],(∀ P:Γ[D],f0 P=f P)&∀ (u:r[m]) (a0:v[m]),WS[o[D],p,gamma,u,a0]->ST[o[D],p,u,f0.toFun,a0,(∇ f0.toFun)]->∃ w:r[m],VariationalBackground D p gamma f0.toFun u a0 w&(∀ P:Γ[D],w P=f P)&if 2 < p then ∃ B:(bd[D])->(bd[D])->RR,HasFullWeightedBoundaryVariation D p gamma f0.toFun (∇ w) B&HasClassicalBoundaryComparison D p gamma (∇ w) B Set.univ (fun _=>1) else ∀ O:S[m+1],IsOpen O->∀ delta:RR,0<delta->(∀ x∈Ω[D]∩O,delta≤‖∇ w x‖)->∀ eta:T[(⊤:O[m+1])],tsupport eta.toFun∩Γ[D]<:O->∃ B:(bd[D])->(bd[D])->RR, HasLocalizedSingularBoundaryVariation D p gamma f0.toFun (∇ w) O eta.toFun B&HasClassicalBoundaryComparison D p gamma (∇ w) B O eta.toFun
def metricVolumeMeasure {n:NN} (U:S[n]) (g:A[n]):Measure E[n]:=(vr[U]).withDensity (fun x=>ENNReal.ofReal (metricDensity g x))
def metricConductivity {n:NN} (g:A[n]):A[n]:=fun x=>metricDensity g x • (g x)⁻¹
def IsInnerH12Trace {m:NN} (D:B[m]) (Ω:O[m+1]) (T:Hk (m+1) 1 (Ω:S[m+1])→Lp RR 2 (surfaceMeasureOn Ω)) (tr:Hk (m+1) 1 (Ω:S[m+1])->(bd[D])):Prop:=(∀ U,BH[D,(tr U)]&ZE[D,(tr U)]=ᵐ[σ[D] ] (T U:r[m]))&∀ A:At[D],∃ C:RR,0≤C&∀ U,boundaryH12AtlasNorm D A (tr U)≤C*hkNorm U
def OuterTraceZero {n:NN} (Ω:O[n]) (S:S[n]) (T:Hk n 1 (Ω:S[n])→Lp RR 2 (surfaceMeasureOn Ω)) (U:Hk n 1 (Ω:S[n])):Prop:=(T U:R[n])=ᵐ[(surfaceMeasureOn Ω).restrict S] fun _=>0
def boundaryFlatProjection {m:NN} (z:X[m]):E[m]:=WithLp.toLp 2 (fun j:I[m]=>z j.castSucc)
def normalJoin {m:NN} (q:E[m]×RR):X[m]:=WithLp.toLp 2 (Fin.cons q.2 (fun j=>q.1 j))
def normalSplit {m:NN} (z:X[m]):E[m]×RR:=(WithLp.toLp 2 (fun j:I[m]=>z j.succ),z 0)
def normalAmbientMap {m:NN} (e:E[m]×RR->X[m]):v[m]:=fun z=>e (normalSplit z)
def normalCoordinateMetric {m:NN} (g:A[(m+1)]) (e:E[m]×RR->X[m]) (q:E[m]×RR):Matrix J[m] J[m] RR:=pullbackMetric g (normalAmbientMap e) (normalJoin q)
def boundaryMetricNormal {m:NN} (D:B[m]) (A:At[D]) (g:A[(m+1)]) (x:Γ[D]):X[m]:=let i:=Classical.choose (A.cover x x.property); let H:=pullbackMetric g (A.chart i).symm; let M:=(H (A.chart i x))⁻¹; let v:=(Real.sqrt (M (Fin.last m) (Fin.last m)))⁻¹ • WithLp.toLp 2 (fun j=>M j (Fin.last m)); fderiv RR (A.chart i).symm (A.chart i x) v
abbrev NormalGeodesicPhase (n:NN):=RR×E[n]×E[n] local notation "Ph[" A "]" => NormalGeodesicPhase A
def normalGeodesicSpray {n:NN} (g:A[n]) (q:Ph[n]):Ph[n]:=(0,q.2.2,-WithLp.toLp 2 (fun k:I[n]=>∑ i:I[n],∑ j:I[n],metricChristoffel g q.2.1 k i j*q.2.2 i*q.2.2 j))
structure MetricNormalGeodesicFlow {m:NN} (D:B[m])
    (g:A[(m+1)]) (r:RR)
    (F:Ph[(m+1)]->RR->Ph[(m+1)]):Prop where
  smooth:C∞[(fun p:Ph[(m+1)]×RR=>F p.1 p.2)]
  initial:∀ q,F q 0=q
  stationary:∀ x∈Γ[D],∀ t,
    F (0,x,0) t=(0,x,0)
  parameter:∀ q t,(F q t).1=q.1
  derivative:∀ x∈Γ[D],
    ∀ v∈cb[(0:X[m]),r],∀ t∈Icc (-2:RR) 2,
      HasDerivAt (F (0,x,v)) (normalGeodesicSpray g (F (0,x,v) t)) t
  radial:∀ x∈Γ[D],
    ∀ v∈cb[(0:X[m]),r],∀ t∈Icc (-2:RR) 2,
      F (0,x,t • v) 1=((F (0,x,v) t).1,(F (0,x,v) t).2.1,t • (F (0,x,v) t).2.2)
def boundaryNormalEndpoint {m:NN} (D:B[m]) (A:At[D]) (F:Ph[(m+1)]->RR->Ph[(m+1)]) (g:A[(m+1)]) (q:Γ[D]×RR):X[m]:=(F (0,(q.1:X[m]),q.2 • boundaryMetricNormal D A g q.1) 1).2.1 local notation "NE[" A "," B "," C "," D "," E "]" => boundaryNormalEndpoint A B C D E
def normalFaceCoordinates {m:NN} {D:B[m]} (A:At[D]) (i:I[A.N]) (q:Γ[D]×RR):E[m]×RR:=(boundaryFlatProjection (A.chart i q.1),q.2)
def normalChartFace {m:NN} {D:B[m]} (A:At[D]) (i:I[A.N]) (y:E[m]):X[m]:=(A.chart i).symm (boundaryFlatEmbedding y)
structure PairedNormalChart {m:NN} (D:B[m])
    (A:At[D]) (g₁ g₂:A[(m+1)])
    (F₁ F₂:Ph[(m+1)]->RR->Ph[(m+1)])
    (x:Γ[D]) where
  chartIndex:I[A.N]
  e₁:OpenPartialHomeomorph (E[m]×RR) X[m]
  e₂:OpenPartialHomeomorph (E[m]×RR) X[m]
  S:Set (E[m]×RR)
  N:Set (Γ[D]×RR)
  smooth₁:C∞[e₁]
  smooth₂:C∞[e₂]
  inverse_smooth₁:C∞[e₁.symm,e₁.target]
  inverse_smooth₂:C∞[e₂.symm,e₂.target]
  open_S:IsOpen S
  source₁:S<:e₁.source
  source₂:S<:e₂.source
  open_N:IsOpen N
  mem_N:(x,0)∈N
  chart_domain:N<:{q | (q.1:X[m])∈(A.chart chartIndex).source}
  coordinate_image:normalFaceCoordinates A chartIndex '' N=S
  endpoint₁:∀ q∈N,NE[D,A,F₁,g₁,q]=e₁ (normalFaceCoordinates A chartIndex q)
  endpoint₂:∀ q∈N,NE[D,A,F₂,g₂,q]=e₂ (normalFaceCoordinates A chartIndex q)
  time_image_open₁:∀ l u:RR,IsOpen
    (boundaryNormalEndpoint D A F₁ g₁ '' (N∩{q | q.2∈Ioo l u}))
  time_image_open₂:∀ l u:RR,IsOpen
    (boundaryNormalEndpoint D A F₂ g₂ '' (N∩{q | q.2∈Ioo l u}))
  face₁:EqOn (fun y=>e₁ (y,0)) (normalChartFace A chartIndex) {y | (y,0)∈e₁.source}
  face₂:EqOn (fun y=>e₂ (y,0)) (normalChartFace A chartIndex) {y | (y,0)∈e₂.source}
  normal₁:∀ q∈e₁.source,
    metricPair g₁ (e₁ q) (fderiv RR e₁ q (0,1)) (fderiv RR e₁ q (0,1))=1&
    ∀ v:E[m],metricPair g₁ (e₁ q) (fderiv RR e₁ q (0,1)) (fderiv RR e₁ q (v,0))=0
  normal₂:∀ q∈e₂.source,
    metricPair g₂ (e₂ q) (fderiv RR e₂ q (0,1)) (fderiv RR e₂ q (0,1))=1&
    ∀ v:E[m],metricPair g₂ (e₂ q) (fderiv RR e₂ q (0,1)) (fderiv RR e₂ q (v,0))=0
  side₁:∀ q∈e₁.source,e₁ q∈Ω[D] ↔ 0<q.2
  side₂:∀ q∈e₂.source,e₂ q∈Ω[D] ↔ 0<q.2
structure OriginalInwardNormalFamily {m:NN} (D:B[m])
    (g₁ g₂:A[(m+1)]) where
  room:S[m+1]
  room_open:IsOpen room
  frontier_subset:Γ[D]<:room
  model₁:A[(m+1)]
  model₂:A[(m+1)]
  model_smooth₁:SPD[univ,model₁]
  model_smooth₂:SPD[univ,model₂]
  model_original₁:EqOn model₁ g₁ (Cl[D]∩room)
  model_original₂:EqOn model₂ g₂ (Cl[D]∩room)
  atlas:At[D]
  radius₁:RR
  radius₂:RR
  radius_pos₁:0<radius₁
  radius_pos₂:0<radius₂
  flow₁:Ph[(m+1)]->RR->Ph[(m+1)]
  flow₂:Ph[(m+1)]->RR->Ph[(m+1)]
  flow_law₁:MetricNormalGeodesicFlow D model₁ radius₁ flow₁
  flow_law₂:MetricNormalGeodesicFlow D model₂ radius₂ flow₂
  pair:∀ x:Γ[D],
    PairedNormalChart D atlas model₁ model₂ flow₁ flow₂ x
open scoped Matrix.Norms.Elementwise in
def OriginalFamilyNormalJetsMatch {m:NN} {D:B[m]} {g₁ g₂:A[(m+1)]} (F:OriginalInwardNormalFamily D g₁ g₂):Prop:=∀ x:Γ[D],∃ O:S[m],IsOpen O&boundaryFlatProjection (F.atlas.chart (F.pair x).chartIndex x)∈O&(∀ y∈O,(y,(0:RR))∈(F.pair x).S)&∀ k:NN,∀ y∈O,iteratedFDerivWithin RR k (normalCoordinateMetric g₁ (F.pair x).e₁) {q:E[m]×RR | 0≤q.2} (y,0) (fun _=>(0,1))= iteratedFDerivWithin RR k (normalCoordinateMetric g₂ (F.pair x).e₂) {q:E[m]×RR | 0≤q.2} (y,0) (fun _=>(0,1))
def normalStrip {m:NN} (D:B[m]) (l u:RR):Set (Γ[D]×RR):=univ×ˢIoo l u
structure OriginalMetricCommonCollar {m:NN}
    (D:B[m]) (g₁ g₂:A[(m+1)])
    (F:OriginalInwardNormalFamily D g₁ g₂) where
  delta:RR
  delta_pos:0<delta
  exterior:OpenPartialHomeomorph X[m] X[m]
  exterior_smooth:C∞[exterior]
  inverse_smooth:C∞[exterior.symm]
  source_bounded:Bornology.IsBounded exterior.source
  target_bounded:Bornology.IsBounded exterior.target
  source_parameter:exterior.source=
    boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ '' normalStrip D (-delta/2) 0
  target_parameter:exterior.target=
    boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ '' normalStrip D (-delta/2) 0
  same_foot_time:∀ x:Γ[D],∀ t∈Ioo (-delta/2) 0,
    exterior (NE[D,F.atlas,F.flow₁,F.model₁,(x,t)])=
      NE[D,F.atlas,F.flow₂,F.model₂,(x,t)]
  strip_homeomorph₁:normalStrip D (-delta) delta ≃ₜ
    (boundaryNormalEndpoint D F.atlas F.flow₁ F.model₁ '' normalStrip D (-delta) delta)
  strip_homeomorph₂:normalStrip D (-delta) delta ≃ₜ
    (boundaryNormalEndpoint D F.atlas F.flow₂ F.model₂ '' normalStrip D (-delta) delta)
  strip_reading₁:∀ q,(strip_homeomorph₁ q:X[m])=
    NE[D,F.atlas,F.flow₁,F.model₁,q]
  strip_reading₂:∀ q,(strip_homeomorph₂ q:X[m])=
    NE[D,F.atlas,F.flow₂,F.model₂,q]
  enlarged₁:B[m]
  enlarged₂:B[m]
  closure_inside₁:Cl[D]<:o[enlarged₁]
  closure_inside₂:Cl[D]<:o[enlarged₂]
  exterior_eq₁:exterior.source=
    Ω[enlarged₁] \ Cl[D]
  exterior_eq₂:exterior.target=
    Ω[enlarged₂] \ Cl[D]
  frontier_eq₁:frontier exterior.source=
    Γ[D]∪Γ[enlarged₁]
  frontier_eq₂:frontier exterior.target=
    Γ[D]∪Γ[enlarged₂]
  fixes_frontier:EqOn exterior id (Γ[D])
  metric₂:A[(m+1)]
  metric_smooth₂:SPD[univ,metric₂]
  room₁:S[m+1]
  room₂:S[m+1]
  room_open₁:IsOpen room₁
  room_open₂:IsOpen room₂
  room_contains₁:Γ[D]∪exterior.source<:room₁
  room_contains₂:Γ[D]∪exterior.target<:room₂
  room_regular:room₁<:F.room
  target_room_subset:room₂<:room₁
  original_metric₁:EqOn F.model₁ g₁ (Ω[D]∩room₁)
  original_metric₂:EqOn metric₂ g₂ (Ω[D]∩room₂)
  metric_pullback:EqOn F.model₁ (pullbackMetric metric₂ exterior) exterior.source
def weightedLiftCost {n:NN} (D:D[n]) (p:RR) (γ:R[n]) (a:V[n]) (G:Lp E[n] 2 (μ[o[D] ])):RR:=sInf {q:RR | ∃ z:Lp E[n] 2 (μ[o[D] ]),z-G∈M[o[D],p,γ,a]&q=‖z‖^2}
def IsWeightedBoundaryLift {m:NN} (D:B[m]) (p:RR) (γ:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR) (L:(bd[D])->Lp X[m] 2 (μ[o[D] ])):Prop:=(∀ f g,BH[D,f]->BH[D,g]->L (f+g)=L f+L g)&(∀ c:RR,∀ f,BH[D,f]->L (c • f)=c • L f)&(∀ f g,BH[D,f]->BH[D,g]->ZE[D,f]=ᵐ[σ[D] ] ZE[D,g]->L f=L g)&(∀ A:At[D],∃ C:RR,0≤C&∀ f,BH[D,f]->‖L f‖≤C*boundaryH12AtlasNorm D A f)&(∃ χ: T[(⊤:O[m+1])],EqOn χ.toFun (fun _=>1) (Γ[D])&(∀ x∈Cl[D]∩tsupport χ.toFun,a x≠0)&∀ φ:T[(⊤:O[m+1])],L (fun x=>φ (x:X[m]))∈weightedAffineClass o[D] p γ a (∇ (fun x=>χ x*φ x)))&∀ f,BH[D,f]->weightedLiftCost D p γ a (L f)=B f f
def coupledExteriorForm {m:NN} (D:B[m]) (p:RR) (γ:r[m]) (a:v[m]) (Ω:O[m+1]) (g:A[(m+1)]) (tr:Hk (m+1) 1 (Ω:S[m+1])->(bd[D])) (L:(bd[D])->Lp X[m] 2 (μ[o[D] ])) (U:Hk (m+1) 1 (Ω:S[m+1])) (z:M[o[D],p,γ,a]) (V:Hk (m+1) 1 (Ω:S[m+1])) (w:M[o[D],p,γ,a]):RR:=(∫ x,matrixPairDensity (metricConductivity g) (dg[U]) (dg[V]) x ∂μ[Ω])+⟪L (tr U)+z.val,L (tr V)+w.val⟫_RR
def IsOuterJetModel {n:NN} (Ω:O[n]) (S:S[n]) (T:Hk n 1 (Ω:S[n])→Lp RR 2 (surfaceMeasureOn Ω)) (J:ClosedSubmodule RR (HkAmbient n 1 (Ω:S[n]))):Prop:=∀ U:HkAmbient n 1 (Ω:S[n]),U∈J.toSubmodule ↔ ∃ h:IsHkJet U,OuterTraceZero Ω S T ⟨U,h⟩
def outerJetReadout {n:NN} (Ω:O[n]) (S:S[n]) (T:Hk n 1 (Ω:S[n])→Lp RR 2 (surfaceMeasureOn Ω)) (J:ClosedSubmodule RR (HkAmbient n 1 (Ω:S[n]))) (hJ:IsOuterJetModel Ω S T J) (U:J.toSubmodule):Hk n 1 (Ω:S[n]):=⟨U.val,((hJ U.val).mp U.property).choose⟩
def IsCoupledExteriorHilbertSource {m:NN} (D:B[m]) (p:RR) (γ:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR) (Ω:O[m+1]) (S:S[m+1]) (g:A[(m+1)]) (T:Hk (m+1) 1 (Ω:S[m+1])→Lp RR 2 (surfaceMeasureOn Ω)) (tr:Hk (m+1) 1 (Ω:S[m+1])->(bd[D])) (J:ClosedSubmodule RR (HkAmbient (m+1) 1 (Ω:S[m+1]))) (hJ:IsOuterJetModel Ω S T J) (L:(bd[D])->Lp X[m] 2 (μ[o[D] ])) (b: (J.toSubmodule×M[o[D],p,γ,a])→L[RR] StrongDual RR (J.toSubmodule×M[o[D],p,γ,a])) (Q:StrongDual RR J.toSubmodule→L[RR] (J.toSubmodule×M[o[D],p,γ,a])):Prop:=IsSurfaceH1Trace Ω T&IsInnerH12Trace D Ω T tr&IsWeightedBoundaryLift D p γ a B L&(∀ u v:J.toSubmodule×M[o[D],p,γ,a],it[(matrixPairDensity (metricConductivity g) (dg[(outerJetReadout Ω S T J hJ u.1)]) (dg[(outerJetReadout Ω S T J hJ v.1)])),(μ[Ω])]&b u v=coupledExteriorForm D p γ a Ω g tr L (outerJetReadout Ω S T J hJ u.1) u.2 (outerJetReadout Ω S T J hJ v.1) v.2)&(∀ u v,b u v=b v u)&(∃ c:RR,0<c&∀ u,c*‖u‖^2≤b u u)&(∀ ell:StrongDual RR J.toSubmodule,∀ v,b (Q ell) v=ell v.1)&∀ (ell:StrongDual RR J.toSubmodule) (u:J.toSubmodule×M[o[D],p,γ,a]),(∀ v,b u v=ell v.1)->u=Q ell
structure CoupledExteriorData {m:NN}
    (D:B[m]) (p:RR)
    (γ:r[m]) (a:v[m])
    (B:(bd[D])->
      (bd[D])->RR)
    (Ω:O[m+1]) (S:S[m+1]) (g:A[(m+1)]) where
  trace:Hk (m+1) 1 (Ω:S[m+1])→Lp RR 2 (surfaceMeasureOn Ω)
  innerTrace:Hk (m+1) 1 (Ω:S[m+1])->
    (bd[D])
  exteriorSpace:ClosedSubmodule RR (HkAmbient (m+1) 1 (Ω:S[m+1]))
  full_kernel:IsOuterJetModel Ω S trace exteriorSpace
  lift:(bd[D])->
    Lp X[m] 2 (μ[o[D] ])
  form:(exteriorSpace.toSubmodule×M[o[D],p,γ,a])→L[RR]
    StrongDual RR (exteriorSpace.toSubmodule×M[o[D],p,γ,a])
  source:StrongDual RR exteriorSpace.toSubmodule→L[RR]
    (exteriorSpace.toSubmodule×M[o[D],p,γ,a])
  fullSource:StrongDual RR
    (exteriorSpace.toSubmodule×M[o[D],p,γ,a])→L[RR]
    (exteriorSpace.toSubmodule×M[o[D],p,γ,a])
  full_property:IsCoupledExteriorHilbertSource D p γ a B Ω S g
    trace innerTrace exteriorSpace full_kernel lift form source
  source_is_full:∀ ell,source ell=fullSource
    (ell.comp (ContinuousLinearMap.fst RR exteriorSpace.toSubmodule
      (M[o[D],p,γ,a])))
  full_equation:∀ ell v,form (fullSource ell) v=ell v
  full_unique:∀ ell u,(∀ v,form u v=ell v)->u=fullSource ell
def IsCanonicalCoupledH1Reading {m:NN} (D:B[m]) (p:RR) (γ:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR) (Ω:O[m+1]) (S:S[m+1]) (g:A[(m+1)]) (d:CoupledExteriorData D p γ a B Ω S g) (V:O[m+1]) (R:(d.exteriorSpace.toSubmodule×M[o[D],p,γ,a])→L[RR] HkAmbient (m+1) 1 (univ:S[m+1])) (hR:∀ u,IsHkJet (R u)):Prop:=(∀ u,hkBase ⟨R u,hR u⟩=ᵐ[μ[Ω] ] hkBase (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel u.1))&(∀ u,h1Gradient ⟨R u,hR u⟩=ᵐ[μ[Ω] ] dg[(outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel u.1)])&∀ u,(fun x=>LS[p,(γ x),(a x),(h1Gradient ⟨R u,hR u⟩ x)]) =ᵐ[vr[(Ω[D]∩(V:S[m+1]))] ] fun x=>d.lift (d.innerTrace (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel u.1)) x+u.2.val x
def HasMetricBallDirichletComparison {n:NN} (T:O[n]) (g:A[n]) (H:K[n]):Prop:=∀ (P:E[n]) (r:RR),0<r->cb[P,r]<:(T:S[n])->let W:O[n]:=⟨ball P r,isOpen_ball⟩; ∃ GB C:K[n],IsDirichletMatrixKernel W (metricConductivity g) GB&C∞[C,((W:S[n])×ˢ(W:S[n]))]&(∀ x∈W,∀ y∈W,x≠y->H (x,y)-GB (x,y)=C (x,y))&kernelDistribution W H=kernelDistribution W GB+kernelDistribution W C
def HasFullCoupledCompactGreenSources {m:NN} (D Dhat:B[m]) (p:RR) (γ:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR) (Ω:O[m+1]) (S:S[m+1]) (g:A[(m+1)]) (d:CoupledExteriorData D p γ a B Ω S g) (T:S[m+1]) (gJ:A[(m+1)]) (H:k[m]):Prop:=∀ K:S[m+1],IsCompact K->K<:T->∃ V:O[m+1],K∪Γ[D]<:V&(V:S[m+1])<:T&∃ (R:(d.exteriorSpace.toSubmodule×M[o[D],p,γ,a])→L[RR] HkAmbient (m+1) 1 (univ:S[m+1])) (hR:∀ u,IsHkJet (R u)),IsCanonicalCoupledH1Reading D p γ a B Ω S g d V R hR&(∀ F:Lp RR 2 (μ[o[Dhat] ]),(∀ᵐ x ∂μ[o[Dhat] ],x∉K->F x=0)->∃ ell:StrongDual RR (d.exteriorSpace.toSubmodule×M[o[D],p,γ,a]),(∀ test,it[(fun x=>F x*hkBase ⟨R test,hR test⟩ x),(μ[o[Dhat] ])]&ell test=∫ x,F x*hkBase ⟨R test,hR test⟩ x ∂μ[o[Dhat] ] &d.form (d.fullSource ell) test=∫ x,F x*hkBase ⟨R test,hR test⟩ x ∂μ[o[Dhat] ])&∀ φ:T[V],it[(matrixPairDensity (metricConductivity gJ) (h1Gradient ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩) (∇ φ.toFun)),(μ[V])]&it[(fun x=>F x*φ x),(μ[V])]&(∫ x,matrixPairDensity (metricConductivity gJ) (h1Gradient ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩) (∇ φ.toFun) x ∂μ[V])=∫ x,F x*φ x ∂μ[V])&∀ f:T[o[Dhat] ],tsupport f.toFun<:V->∃ (ell:StrongDual RR (d.exteriorSpace.toSubmodule×M[o[D],p,γ,a])) (v:r[m]),(∀ test,it[(fun x=>f x*hkBase ⟨R test,hR test⟩ x),(μ[o[Dhat] ])]&ell test=∫ x,f x*hkBase ⟨R test,hR test⟩ x ∂μ[o[Dhat] ])&C∞[v,(V:S[m+1])]&v=ᵐ[μ[V] ] hkBase ⟨R (d.fullSource ell),hR (d.fullSource ell)⟩&∀ x∈V,it[(fun y=>H (x,y)*f y),(μ[o[Dhat] ])]&(∫ y,H (x,y)*f y ∂μ[o[Dhat] ])=v x
def IsExteriorMetricIntegralLoad {m:NN} (D:B[m]) (p:RR) (γ:r[m]) (a:v[m]) (B:(bd[D])->(bd[D])->RR) (Ω:O[m+1]) (S:S[m+1]) (g:A[(m+1)]) (d:CoupledExteriorData D p γ a B Ω S g) (Load:Lp RR 2 (metricVolumeMeasure (Ω:S[m+1]) g)→L[RR] StrongDual RR d.exteriorSpace.toSubmodule):Prop:=∀ F j,it[(fun x=>F x*hkBase (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel j) x),(metricVolumeMeasure (Ω:S[m+1]) g)]&Load F j=∫ x,F x*hkBase (outerJetReadout Ω S d.trace d.exteriorSpace d.full_kernel j) x ∂metricVolumeMeasure (Ω:S[m+1]) g
def NormalJetGreenComparisonProperties {m:NN} (D:B[m]) (p:RR) (γ₁ γ₂:r[m]) (a₁ a₂:v[m]) (B:(bd[D])->(bd[D])->RR) (F:OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂)):Prop:=∃ c:OriginalMetricCommonCollar D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂) F,let O₁:O[m+1]:=⟨c.exterior.source,c.exterior.open_source⟩; let O₂:O[m+1]:=⟨c.exterior.target,c.exterior.open_target⟩; let S₁:=frontier s[o[c.enlarged₁] ]; let S₂:=frontier s[o[c.enlarged₂] ]; ∃ (d₁:CoupledExteriorData D p γ₁ a₁ B O₁ S₁ F.model₁) (d₂:CoupledExteriorData D p γ₂ a₂ B O₂ S₂ c.metric₂) (e:d₂.exteriorSpace.toSubmodule≃L[RR]d₁.exteriorSpace.toSubmodule),(∀ u,hkBase (outerJetReadout O₁ S₁ d₁.trace d₁.exteriorSpace d₁.full_kernel (e u)) =ᵐ[μ[O₁] ] fun x=>hkBase (outerJetReadout O₂ S₂ d₂.trace d₂.exteriorSpace d₂.full_kernel u) (c.exterior x))&(∀ ell,e (d₂.source (ell.comp e.toContinuousLinearMap)).1=(d₁.source ell).1)&∃ (U:Lp RR 2 (metricVolumeMeasure c.exterior.target c.metric₂)≃ₗᵢ[RR] Lp RR 2 (metricVolumeMeasure c.exterior.source F.model₁)) (Load₁:Lp RR 2 (metricVolumeMeasure c.exterior.source F.model₁)→L[RR] StrongDual RR d₁.exteriorSpace.toSubmodule) (Load₂:Lp RR 2 (metricVolumeMeasure c.exterior.target c.metric₂)→L[RR] StrongDual RR d₂.exteriorSpace.toSubmodule),(∀ f,(U f:r[m])=ᵐ[metricVolumeMeasure c.exterior.source F.model₁] fun x=>f (c.exterior x))&(∀ f,(U.symm f:r[m])=ᵐ[metricVolumeMeasure c.exterior.target c.metric₂] fun y=>f (c.exterior.symm y))&IsExteriorMetricIntegralLoad D p γ₁ a₁ B O₁ S₁ F.model₁ d₁ Load₁&IsExteriorMetricIntegralLoad D p γ₂ a₂ B O₂ S₂ c.metric₂ d₂ Load₂&(∀ f,(Load₁ (U f)).comp e.toContinuousLinearMap=Load₂ f)&(∀ f,e (d₂.source (Load₂ f)).1=(d₁.source (Load₁ (U f))).1)&∃ (T₁ T₂:O[m+1]) (gJ₁ gJ₂:A[(m+1)]) (H₁ H₂:k[m]),c.exterior.source∪Γ[D]∪ boundaryJoinedRegular o[D] a₁ (Γ[D])<:T₁&c.exterior.target∪Γ[D]∪ boundaryJoinedRegular o[D] a₂ (Γ[D])<:T₂&(T₁:S[m+1])<:o[c.enlarged₁]&(T₂:S[m+1])<:o[c.enlarged₂]&SPD[(T₁:S[m+1]),gJ₁]&SPD[(T₂:S[m+1]),gJ₂]&EqOn gJ₁ F.model₁ c.room₁&EqOn gJ₂ c.metric₂ c.room₂&EqOn gJ₁ (linearizedMetric p γ₁ a₁) (boundaryJoinedRegular o[D] a₁ (Γ[D]))&EqOn gJ₂ (linearizedMetric p γ₂ a₂) (boundaryJoinedRegular o[D] a₂ (Γ[D]))&MatrixKernelProperties T₁ (metricConductivity gJ₁) H₁ (kernelDistribution T₁ H₁)&MatrixKernelProperties T₂ (metricConductivity gJ₂) H₂ (kernelDistribution T₂ H₂)&HasMetricBallDirichletComparison T₁ gJ₁ H₁&HasMetricBallDirichletComparison T₂ gJ₂ H₂&HasFullCoupledCompactGreenSources D c.enlarged₁ p γ₁ a₁ B O₁ S₁ F.model₁ d₁ (T₁:S[m+1]) gJ₁ H₁&HasFullCoupledCompactGreenSources D c.enlarged₂ p γ₂ a₂ B O₂ S₂ c.metric₂ d₂ (T₂:S[m+1]) gJ₂ H₂&∀ x∈c.exterior.source,∀ y∈c.exterior.source,x≠y->H₁ (x,y)=H₂ (c.exterior x,c.exterior y)
def NormalJetGreenComparison:Prop:=∀ {m:NN} (D:B[m]),3 ≤ m+1->∀ p:RR,1<p->p≠2->∀ (γ₁ γ₂:r[m]) (a₁ a₂:v[m]),PW[o[D],γ₁]->PW[o[D],γ₂]->ContinuousOn a₁ (Cl[D])->ContinuousOn a₂ (Cl[D])->(∀ x∈Γ[D],a₁ x≠0)->(∀ x∈Γ[D],a₂ x≠0)->C∞[a₁,(boundaryJoinedRegular o[D] a₁ (Γ[D]))]->C∞[a₂,(boundaryJoinedRegular o[D] a₂ (Γ[D]))]->∀ B:(bd[D])->(bd[D])->RR, IsWeightedBoundaryForm D p γ₁ a₁ (fun _=>1) B->IsWeightedBoundaryForm D p γ₂ a₂ (fun _=>1) B->∀ F:OriginalInwardNormalFamily D (linearizedMetric p γ₁ a₁) (linearizedMetric p γ₂ a₂),OriginalFamilyNormalJetsMatch F->NormalJetGreenComparisonProperties D p γ₁ γ₂ a₁ a₂ B F
def LiteralConjugatedCorrectionBallBounds:Prop:= ∀ (X Y W:Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace X] (h d Cr Cs Cm Ce L delta rho F0:ℝ), 0<h->0≤Cr->0≤Cs->0≤Cm->0≤Ce->0≤L->0≤rho->0≤F0-> ∀ (R:Y →L[ℝ] X) (S:Y →L[ℝ] Y) (M:W →L[ℝ] W) (E:X →L[ℝ] W) (N:W->Y) (f:Y), ‖R‖≤Cr/h->‖S‖≤Cs->‖M‖≤Cm->‖E‖≤Ce->‖f‖≤F0->N 0=0-> (∀ r:ℝ,0≤r->h^(-d)*r≤delta->∀ u v:W, ‖u‖≤r->‖v‖≤r->‖N u-N v‖≤(L*h^(-d))*r*‖u-v‖)-> h^(-d)*((Cm*Ce)*rho)≤delta-> ((Cr/h)*Cs)*F0≤rho/2-> ((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho≤1/2-> let T:X->X:=fun v=>-R (S (f+N (M (E v)))); ‖T 0‖≤((Cr/h)*Cs)*F0& (∀ v w:X,‖v‖≤rho->‖w‖≤rho-> ‖T v-T w‖≤((Cr/h)*Cs)*(L*(Cm*Ce)^2*h^(-d))*rho*‖v-w‖& ‖T v-T w‖≤(1/2:ℝ)*‖v-w‖)& ∀ v:X,‖v‖≤rho->‖T v‖≤rho
def correctedProfileCoordinates {n:ℕ} (p h:ℝ) (ell theta:Space (n+2)×ℝ->ℝ) (x:Space (n+2)):Space (n+2):= WithLp.toLp 2 (fun i=> if i=0 then x 0+h*ell (x,h)+h*Real.log (profileRadius p (x 1/h+theta (x,h))) else if i=1 then -h*inverseProfilePhase p (x 1/h+theta (x,h))/Real.sqrt (p-1) else x i)
def correctedFiniteWave {n:ℕ} (p h:ℝ) (ell theta:Space (n+2)×ℝ->ℝ) (W:Space (n+2)×ℝ->ℝ) (r:Space (n+2)->ℝ) (x:Space (n+2)):ℝ:= approximationWave h 0 1 (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) W x+ Real.exp (correctedProfileCoordinates p h ell theta x 0/h)* r (correctedProfileCoordinates p h ell theta x)
def relativeCorrectionGradient {n:ℕ} (h:ℝ) (r:Space (n+2)->ℝ) (y:Space (n+2)):Space (n+2):= r y • es[(0:I[n+2]),1]+h • _root_.gradient r y
def ClosedFiniteNonlinearCorrections:Prop:= ∀ {n k:ℕ} (U D:D[(n+2)]), closure (D.carrier:Set (Space (n+2)))<:(U.carrier:Set (Space (n+2)))-> ∀ (p:ℝ),1<p->∀ (c:Space (n+2)->ℝ),C∞[c]-> ((n+2:ℕ):ℝ)<2*((k+1:ℕ):ℝ)->3+(n+2)/2≤k+2-> ∀ (M:ℝ),1+((n+2:ℕ):ℝ)/2<M-> ∃ J:ℕ,M≤(J:ℝ)& ∃ d:SmoothProfileCoefficients (n+2) (pr[p]), ∃ Csharp epsilon:ℝ,0<Csharp&0<epsilon&epsilon≤1& (∀ tau:ℝ,0<tau->∃ delta:ℝ,0<delta&delta≤epsilon& ∀ h:ℝ,0<h->h≤delta->Csharp*h^(M-((n+2:ℕ):ℝ)/2)≤tau)& let ell:=finiteAmplitudeFamily d.ell J; let theta:=finiteAmplitudeFamily d.theta J; let W:=finiteProfileFamily p d.corrector J; ∀ h:ℝ,0<h->h≤epsilon-> ∃ Phi:Space (n+2)≃ₜSpace (n+2), (∀ x,Phi x=correctedProfileCoordinates p h ell theta x)& C∞[Phi]&C∞[Phi.symm]& ∃ r:Space (n+2)->ℝ,ContDiff ℝ 2 r& let u:=correctedFiniteWave p h ell theta (profileFamilyAt W h) r; let V:TopologicalSpace.Opens (Space (n+2)):= ⟨Phi ⁻¹' (D.carrier:Set (Space (n+2))),D.carrier.isOpen.preimage Phi.continuous⟩; C∞[u,(V:Set (Space (n+2)))]& (∀ x∈V,0<‖_root_.gradient u x‖)& (∀ x∈V,(∑ i:I[n+2],cp[i,(fun y=>Real.exp (c y)*‖_root_.gradient u y‖^(p-2)*_root_.gradient u y i),x])=0)& (∀ phi:T[V],(∫ x,⟪ (Real.exp (c x)*‖_root_.gradient u x‖^(p-2)) • _root_.gradient u x, _root_.gradient (phi:Space (n+2)->ℝ) x⟫_ℝ)=0)& (∀ y∈closure (D.carrier:Set (Space (n+2))), ‖relativeCorrectionGradient h r y‖≤Csharp*h^(M-((n+2:ℕ):ℝ)/2)& ‖(fderiv ℝ Phi (Phi.symm y)).adjoint (relativeCorrectionGradient h r y)‖≤ Csharp*h^(M-((n+2:ℕ):ℝ)/2))& ∀ y∈closure (D.carrier:Set (Space (n+2))), (Real.exp (y 0/h)/h)/8<‖_root_.gradient u (Phi.symm y)‖
theorem palomar_nonlinear_DN_global_uniqueness:∀ {m:NN} (D:B[m]) (hn:2 < m + 1) (p:RR) (hp:1 < p) (hpne:p≠2) (γ1 γ2:r[m]) (hγ1:PW[o[D],γ1]) (hγ2:PW[o[D],γ2]) (hDN:SameNonlinearDN o[D] p γ1 γ2),EqOn γ1 γ2 (Cl[D]):=by sorry
theorem palomar_noncritical_solution:∀ (n:NN) (hn:2 ≤ n) (p:RR) (hp:1 < p) (O:S[n]) (hO:IsOpen O) (K:S[n]) (hK:IsCompact K) (hKO:K<:O) (γ:R[n]) (hγ:C∞[γ,O]) (hγpos:∀ x∈O,0 < γ x),∃ (W:O[n]) (u:R[n]),K<:(W:S[n])&IsCompact (closure (W:S[n]))&closure (W:S[n])<:O&C∞[u,(W:S[n])]&(∀ x∈W,0 < ‖g[u] x‖)&(∀ x∈W,(∑ i:I[n], cp[i,(fun y=>γ y * ‖g[u] y‖ ^ (p - 2) * g[u] y i),x])=0)&∀ φ:T[W],(∫ x:E[n],⟪((γ x * ‖g[u] x‖ ^ (p - 2)) • g[u] x),g[(φ:R[n])] x⟫_RR)=0:=by sorry
theorem palomar_smooth_noncritical_Dirichlet_datum:∀ {n:NN} (D:D[n]) (hn:2 ≤ n) (p:RR) (hp:1 < p) (γ:R[n]) (hγ:PW[o[D],γ]),∃ (f u:R[n]) (W:O[n]),C∞[f]&cs[f]&MemW1p o[D] p f (g[f])&WS[o[D],p,γ,u,(g[u])]&ST[o[D],p,u,f,(g[u]),(g[f])]&(∀ x∈Cl[D],f x=u x)&Cl[D]<:(W:S[n])& C∞[u,(W:S[n])]&(∀ x∈W,0 < ‖g[u] x‖)&(∀ x∈W,(∑ i:I[n],cp[i,(fun y=>γ y * ‖g[u] y‖ ^ (p - 2) * g[u] y i),x])=0)&∀ (v:R[n]) (g:V[n]),WS[o[D],p,γ,v,g]->ST[o[D],p,v,f,g,(g[f])]->u =ᵐ[μ[o[D] ] ] v&g[u] =ᵐ[μ[o[D] ] ] g:=by sorry
theorem palomar_second_variation:SecondVariation&NoncriticalBoundaryReduction&(∀ {m:NN} (D:B[m]) (O:S[m+1]) (hO:IsOpen O) (eta K:T[(⊤:O[m+1])]),tsupport eta.toFun∩Γ[D]<:O->∃ phi:T[(⊤:O[m+1])],tsupport phi.toFun<:O&EqOn phi.toFun (fun x=>eta x*K x) (Γ[D])):=by sorry
theorem palomar_boundary_symbol_in_regular_collar:BoundarySymbolInRegularCollar:=by sorry
theorem palomar_cell_periodic_kernel:∀ (p:RR) (hp:1 < p) (v:RR->RR) (hv:C∞[v]),((∀ s,cellOperator p v s=0) ↔ ∃ α β:RR,∀ s,v s=α * wolffWave p s + β * wolffSlope p s)&((∀ s,cellOperator p v s=0)->Function.Periodic v (pr[p])):=by sorry
theorem palomar_cell_periodic_range:∀ (p:RR) (hp:1 < p) (F:RR->RR) (hF:C∞[F]) (hFp:Function.Periodic F (pr[p])),(∃ v:RR->RR,C∞[v]&Function.Periodic v (pr[p])&∀ s,cellOperator p v s=F s) ↔ cellMomentAmplitude p F=0&cellMomentPhase p F=0:=by sorry
theorem palomar_cell_transport_complex_equivalence:∀ {n:NN} (p:RR) (hp:1 < p) (U:S[n+2]) (hU:IsOpen U) (F:E[n+2] × RR->RR) (ell theta:R[n+2]) (hF:C∞[F,(U ×ˢ (univ:Set RR))]) (hFp:∀ x∈U,Function.Periodic (fun s=>F (x,s)) (pr[p])) (hell:C∞[ell,U]) (htheta:C∞[theta,U]),(∃ v:E[n+2] × RR->RR,IsCellTransportFamily p U 0 1 F ell theta v) ↔ ∀ x∈U,coordinateDbar 0 1 (complexSlowField ell theta) x=-((cellMomentAmplitude p (fun s=>F (x,s)):ℂ) + Complex.I * (cellMomentPhase p (fun s=>F (x,s)):ℂ)) / (Real.pi * p:ℂ):=by sorry
theorem palomar_cell_transport_normalized_unique:∀ {n:NN} (p:RR) (hp:1 < p) (U:S[n+2]) (hU:IsOpen U) (F:E[n+2] × RR->RR) (ell theta:R[n+2]) (hF:C∞[F,(U ×ˢ (univ:Set RR))]) (hFp:∀ x∈U,Function.Periodic (fun s=>F (x,s)) (pr[p])) (hell:C∞[ell,U]) (htheta:C∞[theta,U]),((∃ v:E[n+2] × RR->RR,IsNormalizedCellFamily p U (fun z=>-transportFamily p 0 1 F ell theta z) v) ↔ ∀ x∈U,coordinateDbar 0 1 (complexSlowField ell theta) x=-((cellMomentAmplitude p (fun s=>F (x,s)):ℂ) + Complex.I * (cellMomentPhase p (fun s=>F (x,s)):ℂ)) / (Real.pi * p:ℂ))&∀ (v w:E[n+2] × RR->RR),IsNormalizedCellFamily p U (fun z=>-transportFamily p 0 1 F ell theta z) v->IsNormalizedCellFamily p U (fun z=>-transportFamily p 0 1 F ell theta z) w->EqOn v w (U ×ˢ (univ:Set RR)):=by sorry
theorem palomar_cell_transport_local_triple:∀ {n:NN} (p:RR) (hp:1 < p) (K U:S[n+2]) (hK:IsCompact K) (hU:IsOpen U) (hKU:K<:U) (F:E[n+2] × RR->RR) (hF:C∞[F,(U ×ˢ (univ:Set RR))]) (hFp:∀ x∈U,Function.Periodic (fun s=>F (x,s)) (pr[p])),∃ (ell theta:R[n+2]) (v:E[n+2] × RR->RR) (V:S[n+2]),C∞[ell]&C∞[theta]&cs[ell]&cs[theta]& C∞[v]&HasCompactSlowSupport v&(∀ x,Function.Periodic (fun s=>v (x,s)) (pr[p]))&IsOpen V&K<:V&V<:U&IsNormalizedCellFamily p V (fun z=>-transportFamily p 0 1 F ell theta z) v:=by sorry
theorem palomar_finite_approximation: ∀ {n:NN} (p:RR) (hp:1 < p) (U:S[n+2]) (hU:IsOpen U) (gamma:R[n+2]) (hgamma:C∞[gamma,U]) (hpos:∀ x∈U,0<gamma x) (K:S[n+2]) (hK:IsCompact K) (hKU:K<:U) (M:NN), let logWeight:=fun x=>Real.log (gamma x); EqOn (fun x=>Real.exp (logWeight x)) gamma U& (∃ (d:SmoothProfileCoefficients (n+2) (pr[p])) (ε:RR), 0 < ε&0 < profileCutoffRadius p& let ell:=finiteAmplitudeFamily d.ell M; let theta:=finiteAmplitudeFamily d.theta M; let W:=finiteProfileFamily p d.corrector M; (∀ h:RR,0 < h->h < ε->∀ x∈K, profileCutoffRadius p < ‖physicalNormalizedGradient h 0 1 (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) (profileFamilyAt W h) x‖)& ∀ r:NN,∃ C:RR,0 ≤ C&∀ h:RR,0 < h->h < ε-> (∀ k ≤ r,∀ is:I[k]->I[n+2],∀ x∈K, |h ^ k * coordinateWord (List.ofFn is) (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) (profileFamilyAt W h)) x| ≤ C * h ^ (M+1))& scaledCoordinateLInftyCNorm h r K (physicalNormalizedResidual p h 0 1 logWeight (amplitudeFamilyAt ell h) (amplitudeFamilyAt theta h) (profileFamilyAt W h)) ≤ ENNReal.ofReal (C * h ^ (M+1))):=by sorry
theorem palomar_conjugated_right_inverse: ∀ {n:NN} {Ω:O[n+2]} {V:S[n+2]} (p:RR) (hp:1<p) (d:SmoothProfileCoefficients (n+2) (pr[p])) (M:NN) (gamma:R[n+2]) (B:S[n+2]) (hB:IsOpen B) (hgamma:C∞[gamma,B]) (hpos:∀ x∈B,0<gamma x) (hAvg:MapsTo (averagedInverseCoordinates p) (closure (Ω:S[n+2])) B) (hΩ:Bornology.IsBounded (Ω:S[n+2])) (hV:IsOpen V) (hVc:IsCompact (closure V)) (hVΩ:closure V<:Ω), let c:=fun x=>Real.log (gamma x); EqOn (fun x=>Real.exp (c x)) gamma B& (∃ (q:RR->SecondOrderCoefficients (n+2)) (Kc h0 C0:RR) (R:RR->LocalL2 Ω →L[RR] LocalL2 Ω), 1≤Kc&0<h0&h0≤1&0<C0& (∀ h:RR,0<h->h≤h0-> MapsTo (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M)) (closure (Ω:S[n+2])) B& IsCompact (correctedFlattenInverse p h (finiteAmplitudeFamily d.ell M) (finiteAmplitudeFamily d.theta M) '' closure (Ω:S[n+2]))& ‖R h‖≤C0/(h*Real.sqrt Kc)& (∀ f:LocalL2 Ω,‖R h f‖≤C0/(h*Real.sqrt Kc)*‖f‖)& (∀ φ:T[Ω],∀ y∈Ω, transformedLinearizedOperator p d M c h (φ:R[n+2]) y= secondOrderApply h (q h) (φ:R[n+2]) y)& ∀ (f:LocalL2 Ω) (φ:T[Ω]), (∫ y in (Ω:S[n+2]), (R h f:R[n+2]) y* conjugatedSecondOrderAdjoint Kc h (q h) (φ:R[n+2]) y)= ∫ y in (Ω:S[n+2]),(f:R[n+2]) y*φ y)& ∀ k:NN,∃ Cs:RR,0<Cs&∀ h:RR,0<h->h≤h0-> ∀ F:Hk (n+2) k (Ω:S[n+2]), ∃ U:Hk (n+2) (k+2) V, hkBase U=ᵐ[vr[V] ] (R h (hkCoordinate F (jetBaseIndex (n+2) k)):R[n+2])& hkScaledNorm h U≤Cs/h*hkScaledNorm h F):=by sorry
theorem palomar_quadratic_composition:∀ (n m:NN) (hn:2 ≤ n) (hm:(n:RR) < 2*(m:RR)) (δ A:RR) (hδ:0 < δ) (hδ1:δ ≤ 1),∃ B:RR,0 ≤ B&∀ (C:I[n]->I[n]->E[n] × E[n]->E[n]) (hC:∀ i j,C∞[(C i j),{q | q.2∈Metric.ball 0 (2*δ)}]),(∀ i j,∀ α β:JetIndex n (2*m+2),(jetIndexWord α).length+(jetIndexWord β).length ≤ 2*m+2->∀ q:E[n] × E[n],q.2∈Metric.ball 0 (2*δ)-> ‖mixedVectorWord ((jetIndexWord α).map Sum.inl ++ (jetIndexWord β).map Sum.inr) (C i j) q‖ ≤ A)->∀ U V:VectorHk n n m univ,essentialSupNorm (vectorHkBase U)+essentialSupNorm (vectorHkBase V) ≤ δ->∃ W:VectorHk n n m univ,vectorHkBase W =ᵐ[volume] (fun x=>quadraticReaction C x (vectorHkBase U x) - quadraticReaction C x (vectorHkBase V x))&vectorHkNorm W ≤ B * ((essentialSupNorm (vectorHkBase U)+essentialSupNorm (vectorHkBase V)) * vectorHkDistance U V + (vectorHkNorm U+vectorHkNorm V) * essentialSupNorm (fun x=>vectorHkBase U x-vectorHkBase V x)):=by sorry
theorem palomar_weighted_green_source:WeightedGreenSource:=by sorry
theorem palomar_local_metric_continuation:LocalMetricContinuation:=by sorry
theorem palomar_local_green_singularity_and_dilation:LocalGreenSingularityAndDilation:=by sorry
theorem palomar_local_green_second_jets:LocalGreenSecondJets:=by sorry
theorem palomar_paired_green_hessians:PairedGreenHessians:=by sorry
theorem palomar_paired_green_coordinates:PairedGreenCoordinates:=by sorry
theorem palomar_flux_quadratic_global_uniqueness:∀ {m:NN} (D:B[m]) (hn:2 < m + 1) (p:RR) (hp:1 < p) (hpne:p≠2) (γ1 γ2:r[m]) (hγ1:PW[o[D],γ1]) (hγ2:PW[o[D],γ2]) (f0:r[m]) (hf0:C∞[f0]) (u1:r[m]) (g1:v[m]) (hu1:WS[o[D],p,γ1,u1,g1]) (ht1:ST[o[D],p,u1,f0,g1,(∇ f0)]) (hg1:ContinuousOn g1 (Cl[D])) (hNon1:∀ x∈Cl[D],g1 x≠0) (hFlux:SameFluxAtOneDatum o[D] p γ1 γ2 f0 (∇ f0)) (hQ:∀ φ:T[(⊤:O[m + 1])],quadraticBoundaryValue o[D] p γ1 f0 (∇ f0) φ.toFun (∇ φ.toFun)=quadraticBoundaryValue o[D] p γ2 f0 (∇ f0) φ.toFun (∇ φ.toFun)),EqOn γ1 γ2 (Cl[D]):=by sorry
theorem palomar_boundary_gauge_identity:BoundaryGaugeIdentity:=by sorry
theorem palomar_overlap_gauge_identity:OverlapGaugeIdentity:=by sorry
theorem palomar_finite_noncritical_backgrounds_and_full_C2_DN_germ_uniqueness:∀ {m:NN} (D:B[m]) (hn:3 ≤ m+1) (p:RR) (hp:1<p) (hp2:p≠2) (a:NR) (ha:0<a) (ha1:a<1) (K:Set (SmoothC1AlphaWeight D a)) (hK:IsCompact K) (hKne:K.Nonempty),∃ (N:NN) (f:I[N]->T[(⊤:O[m+1])]) (c:RR) (U:K->I[N]->r[m]),1≤N&0<c&(∀ i,SmoothBoundaryFunction D (fun P:Γ[D]=>(f i).toFun P))&(∀ x i,ContDiff RR 1 (U x i)&WS[o[D],p,(smoothC1AlphaWeightRepresentative x.val),(U x i),(∇ (U x i))]&ST[o[D],p,(U x i),(f i).toFun,(∇ (U x i)),(∇ (f i).toFun)]&EqOn (U x i) (f i).toFun (Γ[D])&∀ (u:r[m]) (g:v[m]),WS[o[D],p,(smoothC1AlphaWeightRepresentative x.val),u,g]->ST[o[D],p,u,(f i).toFun,g,(∇ (f i).toFun)]->U x i=ᵐ[μ[o[D] ] ]u&∇ (U x i)=ᵐ[μ[o[D] ] ]g)&(∀ x,∃ i:I[N],∀ y∈Cl[D],c≤‖∇ (U x i) y‖&∇ (U x i) y≠0)&∀ x1 x2:K,(∀ i:I[N],SameFullC2DNGermAt D p a (smoothC1AlphaWeightRepresentative x1.val) (smoothC1AlphaWeightRepresentative x2.val) (fun P:Γ[D]=>(f i).toFun P))->x1.val=x2.val:=by sorry
theorem palomar_normal_jet_green_comparison:NormalJetGreenComparison:=by sorry
theorem palomar_literal_conjugated_correction_ball_bounds:LiteralConjugatedCorrectionBallBounds:=by sorry
theorem palomar_closed_finite_nonlinear_corrections:ClosedFiniteNonlinearCorrections:=by sorry
end PalomarPaper
end
