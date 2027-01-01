import Primitive1085SectionV2
import Ordinary1084ClosedCoverV3
import Common1084RefinementV2
noncomputable section
set_option autoImplicit false
open Set Function Topology Manifold
open scoped ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
universe u v
/-- Material finite closed-subordinate partition. Both actual geometric entrypoints
below construct this data, rather than accepting a desired partition. -/
structure GC10Data {X:Type u} [TopologicalSpace X] (F:Set X)
 (ι:Type v) (region:ι→Set X) (Smooth:(X→ℝ)→Prop) where
 labels:Finset X
 weight:X→X→ℝ
 index:labels→ι
 continuous:∀p:labels,Continuous (weight p.val)
 nonnegative:∀p:labels,∀y,0≤weight p.val y
 compact:∀p:labels,HasCompactSupport (weight p.val)
 subordinate:∀p:labels,tsupport (weight p.val)⊆region (index p)
 smooth:∀p:labels,Smooth (weight p.val)
 unity:∀y∈F,∑p∈labels,weight p y=1
namespace GC10Data
variable {X:Type u} [TopologicalSpace X] {N:ℕ}
/-- Native entry: only the true finite-action/orbit/open-projection/local-lift
geometry is supplied; the orbit bump, descent, positive denominator and
normalization are constructed internally. -/
theorem ofNative [CompactSpace X] [T2Space X] (A:GC10Primitive1085.Atlas X N):
 Nonempty (GC10Data univ (Fin N)
  (fun i=>(A.chart i).projection '' (A.chart i).domain)
  (GC10Primitive1085.calculus A).regular) :=by
 obtain ⟨P⟩:=GC10Primitive1085.construct A
 exact ⟨⟨P.labels,P.weight,(fun p=>P.index p.val),
  (fun p=>P.continuous p.val),(fun p=>P.nonnegative p.val),(fun p=>P.compact p.val),
  (fun p=>P.subordinate p.val),(fun p=>P.smooth p.val),(fun y _=>P.unity y)⟩⟩

section Ordinary
variable {E Y ι:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [TopologicalSpace Y] [ChartedSpace E Y] [FiniteDimensional ℝ E]
 [IsManifold 𝓘(ℝ,E) ∞ Y] [T2Space Y] [CompactSpace Y]
/-- Ordinary entry: actual open cover of a closed physical F. The same
material normalization constructor is used after genuine singleton cutoffs;
complement-F labels are eliminated by their actual zero values on F. -/
theorem ofOrdinary {F:Set Y} (C:GC10Shared1082.OpenCover Y F ι) (closedF:IsClosed F):
 Nonempty (GC10Data F ι C.region (ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞)) :=by
 classical
 obtain ⟨t,R,h,sum⟩:=GC10Shared1084.ordinary_closed_constructor (E:=E) C closedF
 let idx:t→ι:=fun p=>(h p.val p.property).choose
 have hi:∀p:t,Continuous (R p.val) ∧ (∀y,0≤R p.val y) ∧ HasCompactSupport (R p.val) ∧
  tsupport (R p.val)⊆C.region (idx p) ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (R p.val):=
  fun p=>(h p.val p.property).choose_spec
 exact ⟨⟨t,R,idx,(fun p=>(hi p).1),(fun p=>(hi p).2.1),(fun p=>(hi p).2.2.1),
  (fun p=>(hi p).2.2.2.1),(fun p=>(hi p).2.2.2.2),sum⟩⟩
end Ordinary

/-- The actual compact local scalar section extension for these very weights. -/
theorem nativeSupportExtension [T2Space X] (A:GC10Primitive1085.Atlas X N)
 (D:GC10Data univ (Fin N) (fun i=>(A.chart i).projection '' (A.chart i).domain)
  (GC10Primitive1085.calculus A).regular) (p:D.labels)
 (U K:Set X) (uo:IsOpen U) (kc:IsCompact K) (ku:K⊆U) (c:X→ℝ)
 (cs:∀j:Fin N,ContDiffOn ℝ ∞ (c∘(A.chart j).projection)
  ((A.chart j).domain∩(A.chart j).projection⁻¹' U))
 (zero:∀q∈U,q∉K → c q=0):
 ∃F:X→ℝ,(∀q∈U,F q=D.weight p.val q*c q) ∧ (∀q∉U,F q=0) ∧
 Continuous F ∧ HasCompactSupport F ∧
 tsupport F⊆U∩((A.chart (D.index p)).projection '' (A.chart (D.index p)).domain) ∧
 (∀j:Fin N,ContDiffOn ℝ ∞ (F∘(A.chart j).projection) (A.chart j).domain) ∧
 (∀(j k:Fin N)(z w:GC10Primitive1085.E),
  (A.chart j).projection z=(A.chart k).projection w →
  F ((A.chart j).projection z)=F ((A.chart k).projection w)) :=by
 obtain ⟨F,ins,out,co,cp,supp,sm,ov⟩:=GC10Primitive1085.section_extension A U K uo kc ku
  (D.weight p.val) c (D.smooth p) cs zero
 refine ⟨F,ins,out,co,cp,?_,sm,ov⟩
 intro q hq
 exact ⟨ku (supp hq).1,D.subordinate p (supp hq).2⟩

theorem nativeRefinement (A:GC10Primitive1085.Atlas X N)
 (D:GC10Data univ (Fin N) (fun i=>(A.chart i).projection '' (A.chart i).domain)
  (GC10Primitive1085.calculus A).regular):
 (∀p q:D.labels,HasCompactSupport (fun y=>D.weight p.val y*D.weight q.val y) ∧
 tsupport (fun y=>D.weight p.val y*D.weight q.val y)⊆
  ((A.chart (D.index p)).projection '' (A.chart (D.index p)).domain)∩
  ((A.chart (D.index q)).projection '' (A.chart (D.index q)).domain) ∧
 (GC10Primitive1085.calculus A).regular (fun y=>D.weight p.val y*D.weight q.val y)) ∧
 (∀y,∑p∈D.labels,∑q∈D.labels,D.weight p y*D.weight q y=1) :=by
 constructor
 · intro p q
   have ss:=GC10Shared1084.product_support (D.weight p.val) (D.weight q.val)
   refine ⟨(D.compact p).of_isClosed_subset isClosed_closure (ss.trans inter_subset_left),?_,?_⟩
   · intro y hy; exact ⟨D.subordinate p (ss hy).1,D.subordinate q (ss hy).2⟩
   · intro j; exact (D.smooth p j).mul (D.smooth q j)
 · exact GC10Shared1084.product_refinement_sum D.labels D.labels D.weight D.weight
    (fun y=>D.unity y (mem_univ y)) (fun y=>D.unity y (mem_univ y))

theorem nativeOverlap (A:GC10Primitive1085.Atlas X N)
 (D:GC10Data univ (Fin N) (fun i=>(A.chart i).projection '' (A.chart i).domain)
  (GC10Primitive1085.calculus A).regular)
 (i j:Fin N) (z w:GC10Primitive1085.E) (hz:z∈(A.chart i).domain) (hw:w∈(A.chart j).domain)
 (same:(A.chart i).projection z=(A.chart j).projection w):
 ∃a:OpenPartialHomeomorph GC10Primitive1085.E GC10Primitive1085.E,
 z∈a.source ∧ a z=w ∧ ContDiffOn ℝ ∞ a a.source ∧
 ∀(p:D.labels)(y:GC10Primitive1085.E),y∈a.source →
 D.weight p.val ((A.chart j).projection (a y))=D.weight p.val ((A.chart i).projection y) :=by
 obtain ⟨a,ha,hit,_src,_trg,sm,pr⟩:=A.lift i j z w hz hw same
 exact ⟨a,ha,hit,sm,fun p y hy=>congrArg (D.weight p.val) (pr y hy)⟩
end GC10Data
#print axioms GC10Data.ofNative
#print axioms GC10Data.ofOrdinary
#print axioms GC10Data.nativeSupportExtension
#print axioms GC10Data.nativeRefinement
#print axioms GC10Data.nativeOverlap
end KnotHolonomy.ContractRevision20261117.SourceForward0306
