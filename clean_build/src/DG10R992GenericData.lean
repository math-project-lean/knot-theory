import DG10R991SameFamily
import DG10R989SeededOneStep
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
open Set Function Metric Filter TopologicalSpace
open scoped ContDiff Topology Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceActualCapInteriorModel SourceCapFilledChartedSpace
open SourceCapFilledSmoothManifold SourceActualCapIntrinsicCollar DG08 DG08.NativeCut CurrentSphereGeometry GC01
open DG10R986 DG10R987 DG10R991
open KnotHolonomy.Dots.SharedGeometry

def genericMargin {X:Type*} (T:X→PartialEquiv X E4) (P:X) (r:ℝ) : Set X :=
 (T P).source ∩ (T P) ⁻¹' ball (T P P) (r/2)

structure GenericSchedule {X M:Type*} [TopologicalSpace M]
 (inc:M→X) (T:X→PartialEquiv X E4) (B:Set X) (Smooth:C(Sphere2,M)→Prop)
 (f0 g:C(Sphere2,M)) (N:ℕ) where
 P : Fin N→X
 U : Fin N→Set Sphere2
 K : Fin N→Set Sphere2
 A : Fin N→Set Sphere2
 b : Fin N→C(Sphere2,ℝ)
 r : Fin N→ℝ
 hr : ∀i,0<r i
 hU : ∀i,IsOpen (U i)
 hK : ∀i,IsClosed (K i)
 hKU : ∀i,K i⊆U i
 hA : ∀i,IsCompact (A i)
 hUA : ∀i,U i⊆A i
 hb : ∀i a,0≤b i a ∧ b i a≤1
 hzero : ∀i a,a∉K i→b i a=0
 hbs : ∀i,ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (b i)
 htar : ∀i,closedBall (T (P i) (P i)) (r i)⊆(T (P i)).target
 hint : ∀i z,z∈closedBall (T (P i) (P i)) (r i)→
   (T (P i)).symm z∉B
 e : Fin N→OpenPartialHomeomorph (Sphere2×Sphere2) E4
 C : Fin N→Set E4
 hC : ∀i,IsCompact (C i)
 hCW : ∀i,C i⊆(e i).target
 hα : ∀i,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>((e i).symm z).1) (e i).target
 hβ : ∀i,ContMDiffOn 𝓘(ℝ,E4) (𝓡 2) ∞ (fun z=>((e i).symm z).2) (e i).target
 hplate : ∀i z,z∈(e i).target→((e i).symm z).1∈U i ∧ b i ((e i).symm z).1=1
 hgc : ∀i z,z∈(e i).target→inc (g ((e i).symm z).2)∈(T (P i)).source
 Sep : Set (Sphere2×Sphere2)
 hSep : IsCompact Sep
 hf0 : Smooth f0
 hg : Smooth g
 initialMargin : ∀i a,a∈A i→inc (f0 a)∈genericMargin T (P i) (r i)
 initialSep : ∀z∈Sep,inc (f0 z.1)≠inc (g z.2)


def GenericCoreRegular {X M:Type*} [TopologicalSpace M]
 {inc:M→X} {T:X→PartialEquiv X E4} {B:Set X} {Smooth:C(Sphere2,M)→Prop}
 {f0 g:C(Sphere2,M)} {N:ℕ}
 (D:GenericSchedule inc T B Smooth f0 g N) (f:C(Sphere2,M)) (i:Fin N) : Prop :=
 ∀z∈D.C i,inc (f ((D.e i).symm z).1)=inc (g ((D.e i).symm z).2)→∃Q:X,
 inc (f ((D.e i).symm z).1)∈(T Q).source ∧
 inc (g ((D.e i).symm z).2)∈(T Q).source ∧
 (fderiv ℝ (fun y=>T Q (inc (f ((D.e i).symm y).1))-
   T Q (inc (g ((D.e i).symm y).2))) z).det≠0

structure GenericState {X M:Type*} [TopologicalSpace M]
 {inc:M→X} {T:X→PartialEquiv X E4} {B:Set X} {Smooth:C(Sphere2,M)→Prop}
 {f0 g:C(Sphere2,M)} {N:ℕ}
 (D:GenericSchedule inc T B Smooth f0 g N) (k:ℕ) where
 f : C(Sphere2,M)
 smooth : Smooth f
 homotopy : Nonempty (f0.Homotopy f)
 margin : ∀i a,a∈D.A i→inc (f a)∈genericMargin T (D.P i) (D.r i)
 sep : ∀z∈D.Sep,inc (f z.1)≠inc (g z.2)
 regular : ∀i:Fin N,i.val<k→GenericCoreRegular D f i

def genericInitialState {X M:Type*} [TopologicalSpace M]
 {inc:M→X} {T:X→PartialEquiv X E4} {B:Set X} {Smooth:C(Sphere2,M)→Prop}
 {f0 g:C(Sphere2,M)} {N:ℕ}
 (D:GenericSchedule inc T B Smooth f0 g N) : GenericState D 0 where
 f:=f0
 smooth:=D.hf0
 homotopy:=⟨ContinuousMap.Homotopy.refl f0⟩
 margin:=D.initialMargin
 sep:=D.initialSep
 regular:=by intro i hi; omega
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DG10R992
