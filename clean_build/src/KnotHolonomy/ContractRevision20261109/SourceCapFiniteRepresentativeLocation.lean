import KnotHolonomy.ContractRevision20261109.SourceCapFinitePieceSeparation

/-! The actual finite angular sphere has only two radial body pieces and
the actual lifted strip. For distinct positive amplitudes every common
image point is one of the SAME shared slit-origin points. This localizes
the physical problem; it does not assign an intersection number there. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261109.SourceCapFiniteRepresentativeLocation
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceCapAngularNormalBox SourceCapAngularBodyShrink SourceCapAngularShrinkEnds
open SourceCapCircularStripShrink SourceCapClockwiseDeck SourceCapAngularCylinderFamily
open SourceCapAngularSphereClass SourceCapFinitePieceSeparation SourceActualCurtainRibbonInjectivity
open SourceActualCapSlitSheets SourceCapBranchedCarrier SourceCapBranchedTopology
open SourcePathCylinderHomotopy SourceActualCapMembraneSphere001

def capFiniteBodyOffset (a : ℝ) (positive : Bool) : ℝ := if positive then a else -a

theorem capFiniteBodyOffset_square (a : ℝ) (positive : Bool) :
    capFiniteBodyOffset a positive ^2=a^2 := by cases positive <;> simp [capFiniteBodyOffset]

theorem capFiniteBodyOffset_ne (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a≠b)
    (positive other : Bool) : capFiniteBodyOffset a positive≠capFiniteBodyOffset b other := by
  cases positive <;> cases other <;> simp only [capFiniteBodyOffset,Bool.false_eq_true,reduceIte] <;>
    intro h <;> apply hab <;> linarith

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capFiniteBodyOffset_ribbon (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (positive : Bool) :
    ‖capFiniteBodyOffset a positive‖≤curtainRibbonWidth x d := by
  cases positive
  · exact negativeAngular_ribbon x d a ha haw
  · exact positiveAngular_ribbon x d a ha haw

variable (n : ℕ)

def capFiniteBodyIndex (e : CapSlitCoverFiber x d n) (positive : Bool) : CapSlitCoverFiber x d n :=
  if positive then e else capClockwiseSlitIndex x d n e

def capFiniteBodyPoint (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    (e : CapSlitCoverFiber x d n) (positive : Bool) (p : CapInteriorCore x d) (t : I) :
    CapFilledCarrier x d n :=
  capAngularBodyShrink x d (capFiniteBodyOffset a positive)
    (capFiniteBodyOffset_ribbon x d a ha haw positive) n (capFiniteBodyIndex x d n e positive)
    (1,(p.val,t))

theorem capFiniteBodyPoint_zero (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    (e : CapSlitCoverFiber x d n) (positive : Bool) (p : CapInteriorCore x d) :
    capFiniteBodyPoint x d n a ha haw e positive p 0=
      capCoverInclusion x d n (capFiniteBodyIndex x d n e positive).val :=
  capAngularBodyShrink_origin x d _ _ n _ 1 p.val

def capFiniteAngularPieces (a : ℝ) (ha : 0<a) (haw : a≤capAngularBoxWidth x d)
    (e : CapSlitCoverFiber x d n) : Set (CapFilledCarrier x d n) :=
  {y | (∃ positive p t,y=capFiniteBodyPoint x d n a ha haw e positive p t) ∨
    ∃ p t,y=capCircularStripShrink x d a ha haw n e (1,(t,p))}

theorem capFiniteAngularSphere_mem_pieces (hn : 0<n) (a : ℝ) (ha : 0<a)
    (haw : a≤capAngularBoxWidth x d) (e : CapSlitCoverFiber x d n)
    {p : CapSurface x} (γ : Path p p) (z : TauCeti.Sphere2) :
    capFiniteAngularSphereMap x d n hn e a ha haw γ z∈capFiniteAngularPieces x d n a ha haw e := by
  obtain ⟨q,rfl⟩:=TauCeti.suspensionToSphere_surjective z
  change pathSphereMap (capAngularSlicePath x d n hn e a ha haw
    (capInteriorCoreCircle x d γ) 1) (TauCeti.suspensionToSphere q)∈_
  rw [pathSphereMap_suspension]
  change capAngularFamilyJoinedPath x d n hn e a ha haw
    (capInteriorCoreCircle x d γ) q.1 (1,q.2)∈_
  simp only [capAngularFamilyJoinedPath,Path.trans_apply]
  split_ifs
  · exact Or.inl ⟨true,capInteriorCoreCircle x d γ q.2,_,rfl⟩
  · exact Or.inr ⟨capInteriorCoreCircle x d γ q.2,_,rfl⟩
  · exact Or.inl ⟨false,capInteriorCoreCircle x d γ q.2,_,rfl⟩

theorem capFiniteAngularPieces_intersection (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (haw : a≤capAngularBoxWidth x d) (hbw : b≤capAngularBoxWidth x d) (hab : a≠b)
    (e f : CapSlitCoverFiber x d n) (y : CapFilledCarrier x d n)
    (hy : y∈capFiniteAngularPieces x d n a ha haw e)
    (hz : y∈capFiniteAngularPieces x d n b hb hbw f) :
    ∃ positive other, capFiniteBodyIndex x d n e positive=capFiniteBodyIndex x d n f other ∧
      y=capCoverInclusion x d n (capFiniteBodyIndex x d n e positive).val := by
  have hsq:a^2≠b^2:=by intro h;apply hab;nlinarith
  rcases hy with ⟨positive,p,t,rfl⟩|⟨p,t,rfl⟩
  · rcases hz with ⟨other,q,u,he⟩|⟨q,u,he⟩
    · have h:=(capFiniteBodies_eq_iff_origin x d n
        (capFiniteBodyOffset a positive) (capFiniteBodyOffset b other)
        (capFiniteBodyOffset_ribbon x d a ha haw positive)
        (capFiniteBodyOffset_ribbon x d b hb hbw other)
        (capFiniteBodyOffset_ne a b ha hb hab positive other)
        (capFiniteBodyIndex x d n e positive) (capFiniteBodyIndex x d n f other)
        p.val q.val t u).mp he
      exact ⟨positive,other,h.2.2,by rw [h.1,capFiniteBodyPoint_zero]⟩
    · exact False.elim (capFiniteStrip_ne_body x d n b (capFiniteBodyOffset a positive) hb hbw
        (capFiniteBodyOffset_ribbon x d a ha haw positive)
        (by rw [capFiniteBodyOffset_square];exact Ne.symm hsq)
        f (capFiniteBodyIndex x d n e positive) q p.val u t he.symm)
  · rcases hz with ⟨other,q,u,he⟩|⟨q,u,he⟩
    · exact False.elim (capFiniteStrip_ne_body x d n a (capFiniteBodyOffset b other) ha haw
        (capFiniteBodyOffset_ribbon x d b hb hbw other)
        (by rw [capFiniteBodyOffset_square];exact hsq)
        e (capFiniteBodyIndex x d n f other) p q.val t u he)
    · exact False.elim (capFiniteStrips_disjoint x d n a b ha hb haw hbw hab e f p q t u he)

theorem capFiniteAngularSpheres_intersection (hn : 0<n) (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (haw : a≤capAngularBoxWidth x d) (hbw : b≤capAngularBoxWidth x d) (hab : a≠b)
    (e f : CapSlitCoverFiber x d n) {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (z w : TauCeti.Sphere2)
    (he : capFiniteAngularSphereMap x d n hn e a ha haw γ z=
      capFiniteAngularSphereMap x d n hn f b hb hbw η w) :
    ∃ positive other, capFiniteBodyIndex x d n e positive=capFiniteBodyIndex x d n f other ∧
      capFiniteAngularSphereMap x d n hn e a ha haw γ z=
        capCoverInclusion x d n (capFiniteBodyIndex x d n e positive).val := by
  apply capFiniteAngularPieces_intersection x d n a b ha hb haw hbw hab e f _
  · exact capFiniteAngularSphere_mem_pieces x d n hn a ha haw e γ z
  · rw [he]
    exact capFiniteAngularSphere_mem_pieces x d n hn b hb hbw f η w

#print axioms capFiniteAngularSphere_mem_pieces
#print axioms capFiniteAngularSpheres_intersection
end KnotHolonomy.ContractRevision20261109.SourceCapFiniteRepresentativeLocation
