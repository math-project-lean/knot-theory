import GG39bOriginalCoreProductEstimates

/-! Every member of the full original-A family, including compact-core
members and members on the opposite end, has its actual fixed native product
representative. The opposite end is zero by true original end disjointness. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalProducts
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open Geometry.GG41Original Geometry.GG41Product
open GG39bOriginalNative GG39bOriginalNativeProduct GG39bOriginalTails GG39bOriginalWhole
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

def field (g : Bool) (i : FamilyIndex x d n S hn anchor B) : Completion.Ambient d.disk→ℝ :=
  if g then largerGuard x d n S hn anchor B i else scalar x d n S hn anchor B i

def incomingProduct (g : Bool) : FamilyIndex x d n S hn anchor B→IncomingBoundary×ℝ→ℝ :=
  Sum.elim (fun i=>incomingCore x d n S hn anchor B (g,i))
    (fun ik=>Sum.elim (fun i=>GG39bOriginalEstimates.incomingScalar x d n S hn anchor B g i ik.2)
      (fun _=>0) ik.1)

theorem incoming_opposite_zero (g : Bool) (i : OutgoingChartIndex x d n hn) (k : ℤ)
    (p : IncomingBoundary×Completion.PositiveTime) :
    field x d n S hn anchor B g (.inr (.inr i,k)) (GG39bOriginalEnds.incomingPosting x d n p)=0 := by
  have ha : GG39bOriginalEnds.incomingPosting x d n p∉(coordinates x d n S true).source := by
    rw [coordinates_source]
    exact fun h=>Set.disjoint_left.mp (original_ends_disjoint x d n S)
      ⟨(_,p.2),rfl⟩ h
  cases g <;> simp only [field,Bool.false_eq_true,if_false,if_true,largerGuard,scalar,
    Sum.elim_inr,tailScalar,tailLargerGuard,GG39bHeightGrid.scalar,GG39bHeightGrid.guard,
    base,baseGuard,sideBase,sideGuard,GG39bSeparatedEnd.localize_off _ _ _ ha,zero_mul]

theorem incoming_exact (g : Bool) (i : FamilyIndex x d n S hn anchor B)
    (p : IncomingBoundary×Completion.PositiveTime) (hp : (sameBandLevels x d n S hn anchor B).low≤p.2.val) :
    incomingProduct x d n S hn anchor B g i (p.1,p.2.val)=field x d n S hn anchor B g i (GG39bOriginalEnds.incomingPosting x d n p) := by
  cases i with
  | inl i =>
    cases g
    · exact incomingCore_exact x d n S hn anchor B (false,i) p hp
    · exact incomingCore_exact x d n S hn anchor B (true,i) p hp
  | inr ik =>
    rcases ik with ⟨i,k⟩
    cases i with
    | inl i =>
      cases g
      · exact GG39bOriginalEstimates.incoming_scalar_readback x d n S hn anchor B i k p
      · exact GG39bOriginalEstimates.incoming_guard_readback x d n S hn anchor B i k p
    | inr i => exact (incoming_opposite_zero x d n S hn anchor B g i k p).symm

def incomingBound (g : Bool) (m : ℕ) : ℝ := max 0
  (max (GG39bOriginalCoreProducts.incomingDerivativeBound x d n S hn anchor B m)
    (GG39bOriginalEstimates.incomingDerivativeBound x d n S hn anchor B g m))+1

theorem incoming_finite_bound (g : Bool) (m k : ℕ) (hk : k≤m)
    (v : FamilyIndex x d n S hn anchor B) (i : IncomingChartIndex) (q : Model)
    (hq : q.1∈(incomingFixedBoundaryChart i).target)
    (hy : (incomingFixedBoundaryChart i).symm q.1∈tsupport (GG39bActualBoundary.incomingCover.scalar i)) :
    ‖iteratedFDeriv ℝ k (fun z=>incomingProduct x d n S hn anchor B g v ((incomingFixedBoundaryChart i).symm z.1,z.2)) q‖≤
      incomingBound x d n S hn anchor B g m := by
  have hc : GG39bOriginalCoreProducts.incomingDerivativeBound x d n S hn anchor B m≤ incomingBound x d n S hn anchor B g m := by
    unfold incomingBound
    linarith [le_max_left (GG39bOriginalCoreProducts.incomingDerivativeBound x d n S hn anchor B m)
      (GG39bOriginalEstimates.incomingDerivativeBound x d n S hn anchor B g m),
      le_max_right (0:ℝ) (max (GG39bOriginalCoreProducts.incomingDerivativeBound x d n S hn anchor B m)
        (GG39bOriginalEstimates.incomingDerivativeBound x d n S hn anchor B g m))]
  have ht : GG39bOriginalEstimates.incomingDerivativeBound x d n S hn anchor B g m≤ incomingBound x d n S hn anchor B g m := by
    unfold incomingBound
    linarith [le_max_right (GG39bOriginalCoreProducts.incomingDerivativeBound x d n S hn anchor B m)
      (GG39bOriginalEstimates.incomingDerivativeBound x d n S hn anchor B g m),
      le_max_right (0:ℝ) (max (GG39bOriginalCoreProducts.incomingDerivativeBound x d n S hn anchor B m)
        (GG39bOriginalEstimates.incomingDerivativeBound x d n S hn anchor B g m))]
  cases v with
  | inl v => exact (GG39bOriginalCoreProducts.incoming_finite_bound x d n S hn anchor B m k hk i (g,v) q hq hy).trans hc
  | inr ik =>
    rcases ik with ⟨v,l⟩
    cases v with
    | inl v => exact (GG39bOriginalEstimates.incoming_finite_bound x d n S hn anchor B g m k hk i v l q hq hy).trans ht
    | inr v =>
      change ‖iteratedFDeriv ℝ k (0 : Model→ℝ) q‖≤_
      simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      unfold incomingBound
      linarith [le_max_left (0:ℝ) (max (GG39bOriginalCoreProducts.incomingDerivativeBound x d n S hn anchor B m)
        (GG39bOriginalEstimates.incomingDerivativeBound x d n S hn anchor B g m))]

variable [NeZero n]
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) := outgoingBoundaryChartedSpace x d n (NeZero.pos n)

def outgoingProduct (g : Bool) : FamilyIndex x d n S hn anchor B→OutgoingBoundary x d n×ℝ→ℝ :=
  Sum.elim (fun i=>outgoingCore x d n S hn anchor B (g,i))
    (fun ik=>Sum.elim (fun _=>0)
      (fun i=>GG39bOriginalEstimates.outgoingScalar x d n S hn anchor B g i ik.2) ik.1)

theorem outgoing_opposite_zero (g : Bool) (i : IncomingChartIndex) (k : ℤ)
    (p : OutgoingBoundary x d n×Completion.PositiveTime) :
    field x d n S hn anchor B g (.inr (.inl i,k)) (GG39bOriginalEnds.outgoingPosting x d n p)=0 := by
  have ha : GG39bOriginalEnds.outgoingPosting x d n p∉(coordinates x d n S false).source := by
    rw [coordinates_source]
    exact fun h=>Set.disjoint_left.mp (original_ends_disjoint x d n S)
      h ⟨(_,p.2),rfl⟩
  cases g <;> simp only [field,Bool.false_eq_true,if_false,if_true,largerGuard,scalar,
    Sum.elim_inr,tailScalar,tailLargerGuard,GG39bHeightGrid.scalar,GG39bHeightGrid.guard,
    base,baseGuard,Sum.elim_inl,sideBase,sideGuard,GG39bSeparatedEnd.localize_off _ _ _ ha,zero_mul]

theorem outgoing_exact (g : Bool) (i : FamilyIndex x d n S hn anchor B)
    (p : OutgoingBoundary x d n×Completion.PositiveTime) (hp : (sameBandLevels x d n S hn anchor B).low≤p.2.val) :
    outgoingProduct x d n S hn anchor B g i (p.1,p.2.val)=field x d n S hn anchor B g i (GG39bOriginalEnds.outgoingPosting x d n p) := by
  cases i with
  | inl i =>
    cases g
    · exact outgoingCore_exact x d n S hn anchor B (false,i) p hp
    · exact outgoingCore_exact x d n S hn anchor B (true,i) p hp
  | inr ik =>
    rcases ik with ⟨i,k⟩
    cases i with
    | inl i => exact (outgoing_opposite_zero x d n S hn anchor B g i k p).symm
    | inr i =>
      cases g
      · exact GG39bOriginalEstimates.outgoing_scalar_readback x d n S hn anchor B i k p
      · exact GG39bOriginalEstimates.outgoing_guard_readback x d n S hn anchor B i k p

def outgoingBound (g : Bool) (m : ℕ) : ℝ := max 0
  (max (GG39bOriginalCoreProducts.outgoingDerivativeBound x d n S hn anchor B m)
    (GG39bOriginalEstimates.outgoingDerivativeBound x d n S hn anchor B g m))+1

theorem outgoing_finite_bound (hS : S.GeometryConditions) (g : Bool) (m k : ℕ) (hk : k≤m)
    (v : FamilyIndex x d n S hn anchor B) (i : OutgoingChartIndex x d n hn) (q : Model)
    (hq : q.1∈(outgoingFixedBoundaryChart x d n hn i).target)
    (hy : (outgoingFixedBoundaryChart x d n hn i).symm q.1∈tsupport ((GG39bActualBoundary.outgoingCover x d n hn).scalar i)) :
    ‖iteratedFDeriv ℝ k (fun z=>outgoingProduct x d n S hn anchor B g v ((outgoingFixedBoundaryChart x d n hn i).symm z.1,z.2)) q‖≤
      outgoingBound x d n S hn anchor B g m := by
  have hc : GG39bOriginalCoreProducts.outgoingDerivativeBound x d n S hn anchor B m≤outgoingBound x d n S hn anchor B g m := by
    unfold outgoingBound
    linarith [le_max_left (GG39bOriginalCoreProducts.outgoingDerivativeBound x d n S hn anchor B m)
      (GG39bOriginalEstimates.outgoingDerivativeBound x d n S hn anchor B g m),
      le_max_right (0:ℝ) (max (GG39bOriginalCoreProducts.outgoingDerivativeBound x d n S hn anchor B m)
        (GG39bOriginalEstimates.outgoingDerivativeBound x d n S hn anchor B g m))]
  have ht : GG39bOriginalEstimates.outgoingDerivativeBound x d n S hn anchor B g m≤outgoingBound x d n S hn anchor B g m := by
    unfold outgoingBound
    linarith [le_max_right (GG39bOriginalCoreProducts.outgoingDerivativeBound x d n S hn anchor B m)
      (GG39bOriginalEstimates.outgoingDerivativeBound x d n S hn anchor B g m),
      le_max_right (0:ℝ) (max (GG39bOriginalCoreProducts.outgoingDerivativeBound x d n S hn anchor B m)
        (GG39bOriginalEstimates.outgoingDerivativeBound x d n S hn anchor B g m))]
  cases v with
  | inl v => exact (GG39bOriginalCoreProducts.outgoing_finite_bound x d n S hn anchor B hS m k hk i (g,v) q hq hy).trans hc
  | inr ik =>
    rcases ik with ⟨v,l⟩
    cases v with
    | inr v => exact (GG39bOriginalEstimates.outgoing_finite_bound x d n S hn anchor B hS g m k hk i v l q hq hy).trans ht
    | inl v =>
      change ‖iteratedFDeriv ℝ k (0 : Model→ℝ) q‖≤_
      simp only [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
      unfold outgoingBound
      linarith [le_max_left (0:ℝ) (max (GG39bOriginalCoreProducts.outgoingDerivativeBound x d n S hn anchor B m)
        (GG39bOriginalEstimates.outgoingDerivativeBound x d n S hn anchor B g m))]

#print axioms incoming_exact
#print axioms outgoing_finite_bound
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG39bOriginalProducts
