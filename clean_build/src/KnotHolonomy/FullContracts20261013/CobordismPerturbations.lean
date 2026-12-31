import KnotHolonomy.FullContracts20261013.ASDSetup
import KnotHolonomy.FullContracts20261013.CobordismPerturbationData
import KnotHolonomy.FullContracts20261013.BoundaryOrbifoldSobolev

/-!
Concrete fixed-end cobordism perturbations on the ORIGINAL completed pair.
The perturbing vector is specified by the derivative of the literal geometric
holonomy series in the physical -1/2 Tr L2 pairing. It is not a free vector
field. Its native end lift is fixed in the actual bundle frames, with signed
time dt, and the ordinary self-dual projection supplies the factor 1/2.
Only F+ plus the lifted perturbation is admitted to the global equation space.
Separate global L2 admission of raw F or of the perturbation is NOT required.

All existence, smooth extension, gauge invariance, regularity, index comparison
and compactification assertions below are explicit outputs. Definitions alone
do not prove a perturbed cobordism map theorem.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise
namespace KnotHolonomy.FullContracts20261013.CobordismPerturbations
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism (UnitS3)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone BoundaryTransport ManifoldConnections
open FloerPerturbations
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
universe u

section FixedBundle
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/-- Actual spatial restriction in the existing original end framing, imposed on
all smooth sections and every zero-time tangent vector. Temporal gauge is not
assumed: the temporal component is deliberately left unconstrained here. -/
def EndRestrictionRelation (A : S.bundle.NativeConnection) (side : Bool)
    (r : Completion.PositiveTime)
    (B : SmoothConnection (ASDGeometry.endKnot (K := K) side)) : Prop := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  exact ∀ s : ASDConfiguration.Section S.bundle, ASDConfiguration.SmoothSection S.bundle s →
    ∀ (p : UnitS3 × Completion.PositiveTime), p.2 = r →
      ∀ (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p), v.2 = 0 →
      ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp)
        (A s (ASDGeometry.endPoint S.completion side p hp)
          (ASDGeometry.endVector S.completion side p hp v)) =
      mvfderiv Completion.ambientEndModel (ASDReference.endSection S.bundle side s) p v +
        WithLp.toLp 2 (fun i => ∑ j : Fin 2,
          B.val (ASDGeometry.endBoundaryPoint S.completion side p hp)
            (ASDGeometry.endSpatialVector S.completion side p hp v) i j *
          ASDReference.endSection S.bundle side s p j)

/-- The restriction is construction OUTPUT fixed by the preceding literal
connection equation. It is not an independent assignment of endpoint values. -/
structure EndRestrictionOutput (A : S.bundle.NativeConnection) where
  connection : ∀ (side : Bool) (r : Completion.PositiveTime), 1 < r.val →
    SmoothConnection (ASDGeometry.endKnot (K := K) side)
  equation : ∀ side r hr, EndRestrictionRelation S A side r (connection side r hr)
  unique : ∀ side r hr B, EndRestrictionRelation S A side r B → B = connection side r hr

/-- Points of the two actual end regions at which the prescribed perturbation
can be nonzero. The compact core itself carries zero lifted perturbation. -/
def ActiveEnd (q : ASDGeometry.Complement S.completion) : Prop :=
  ∃ (side : Bool) (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val ∧
    ∃ hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
      q = ASDGeometry.endPoint S.completion side p hp

/-- Exact matrix entries of dt wedge xi in the actual end framing, on every
physical bundle vector. dt uses signed global time (+r outgoing, -r incoming).
No unrelated adjoint isomorphism or free self-dual field is accepted. -/
def LiftRepresents (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side))
    (A : S.bundle.NativeConnection) (R : EndRestrictionOutput S A)
    (W : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  (∀ q, ¬ ActiveEnd S q → W q = 0) ∧
  ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val),
    ∀ (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
      (v w : TangentSpace Completion.ambientEndModel p)
      (z : S.bundle.Fiber (ASDGeometry.endPoint S.completion side p hp)),
      ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp)
        (ASDAdjoint.AdjointFiber.toEnd _
          (W (ASDGeometry.endPoint S.completion side p hp)
            ![ASDGeometry.endVector S.completion side p hp v,
              ASDGeometry.endVector S.completion side p hp w]) z) =
      WithLp.toLp 2 (fun i => ∑ j : Fin 2,
        (ASDGeometry.signedEndVelocity side v •
          P.normalizedGradient nu V side p.2.val (R.connection side p.2 ht)
            (ASDGeometry.endBoundaryPoint S.completion side p hp)
            (ASDGeometry.endSpatialVector S.completion side p hp w) -
         ASDGeometry.signedEndVelocity side w •
          P.normalizedGradient nu V side p.2.val (R.connection side p.2 ht)
            (ASDGeometry.endBoundaryPoint S.completion side p hp)
            (ASDGeometry.endSpatialVector S.completion side p hp v)) i j *
          ASDReference.endCoefficient S.bundle side (ASDGeometry.endPoint S.completion side p hp) z j)

abbrev ConnectionCore := ASDClosedGraph.ConnectionCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
abbrev EquationCore := ASDClosedGraph.EquationCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order
abbrev EquationSpace := ASDClosedGraph.EquationSpace S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order

def coreConnection (a : ConnectionCore S) : S.bundle.NativeConnection :=
  ASDClosedGraph.coreConnection S.bundle S.adjoint S.atlas S.metricData.metric S.measure
    S.reference S.nativeAdjoint S.order (fun _ => 1) a

/-- The complete original smooth core graph. Crucially neither F nor W is
required separately to belong to global L2. Tail cancellation is retained by
admitting ONLY the combined self-dual expression, after the actual end lift. -/
def CoreGraph (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side)) :
    Set (S.Configuration × EquationSpace S) :=
  {ab | ∃ (a : ConnectionCore S) (b : EquationCore S)
      (F W : ASDClosedGraph.TwoForm S.bundle) (R : EndRestrictionOutput S (coreConnection S a)),
    ab.1.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1) a ∧
    ab.2.val = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (S.order-2) b ∧
    ASDClosedGraph.CurvatureRepresents S.bundle (coreConnection S a) F ∧
    LiftRepresents S P V (coreConnection S a) R W ∧
    ∀ q, b.val.val q =
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F + W) q).toContinuousMultilinearMap}

def NonlinearGraph (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side)) :=
  closure (CoreGraph S P V)

/-- The perturbed solution carrier is fixed as the zero fiber of the concrete
combined graph on the ORIGINAL phi=1 nonlinear configuration domain. -/
def IsSolution (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side))
    (a : S.Configuration) : Prop :=
  ∃ b : EquationSpace S, b.val = 0 ∧ (a,b) ∈ NonlinearGraph S P V

abbrev Solution (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side)) :=
  {a : S.Configuration // IsSolution S P V a}

/-- Original weak Sobolev gauge transformations, never a closure of gauge orbits. -/
abbrev ModuliCoequalizer (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side)) :=
  Quot (fun a b : Solution S P V => S.Equivalent a.val b.val)

/-- Equality to the original well-defined perturbed PDE is an explicit analytic
output, including nonvacuous existence on the whole original domain. -/
def WellPosedExtensionGoal (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side)) : Prop :=
  ∃ f : S.Configuration → EquationSpace S, Continuous f ∧
    ∀ a b, (a,b) ∈ NonlinearGraph S P V ↔ f a = b

def GaugeInvarianceGoal (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side)) : Prop :=
  ∀ a b : S.Configuration, S.Equivalent a b → (IsSolution S P V a ↔ IsSolution S P V b)

/-- The physical energy must be realized for the perturbed solution itself;
unperturbed ASD positivity or unperturbed energy-existence is not reused here. -/
def FiniteEnergyGoal (P : Data K) (V : ∀ side, SmoothGradientOutput nu (P.family side)) : Prop :=
  ∀ a : Solution S P V, ∃ kappa : ℝ,
    ASDClosedGraph.OriginalKappaRelation S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order a.val kappa

/-- Literal affine native family; the physical deformation already includes phi
before either covariant differentiation or holonomy restriction is taken. -/
def nativeAffineFamily (a b : ASDAdjoint.CovariantTensor S.bundle 1) (t : ℝ) :
    S.bundle.NativeConnection :=
  ASDAdjoint.addToConnection S.bundle S.reference.val.val (fun q => a q + t • b q)

/-- Pointwise derivative of the very same concrete holonomy lift, on the same
actual fibers. No separately supplied perturbation derivative operator appears.
The differentiability and Sobolev operator realization are subsequent outputs. -/
def LiftDerivativeRepresents (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side))
    (a b : ASDAdjoint.CovariantTensor S.bundle 1)
    (derivative : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  ∃ (R : ∀ t : ℝ, EndRestrictionOutput S (nativeAffineFamily S a b t))
    (W : ℝ → ASDClosedGraph.TwoForm S.bundle),
    (∀ t, LiftRepresents S P V (nativeAffineFamily S a b t) (R t) (W t)) ∧
    ∀ (q : ASDGeometry.Complement S.completion) (v w : TangentSpace (𝓡 4) q)
      (z : S.bundle.Fiber q),
      HasDerivAt (fun t : ℝ => ASDAdjoint.AdjointFiber.toEnd _ (W t q ![v,w]) z)
        (ASDAdjoint.AdjointFiber.toEnd _ (derivative q ![v,w]) z) 0

abbrev SourceSpace := ASDLinearization.SourceSpace S.measure S.order
abbrev TargetSpace := ASDLinearization.TargetSpace S.measure S.order
abbrev InputCore := ASDLinearization.InputCore S.bundle S.adjoint S.atlas
  S.metricData.metric S.measure S.reference S.nativeAdjoint S.order

/-- A canonical three-variable core graph records background, variation and
ordinary gauge-fixed derivative together. Taking its closure allows original
rough backgrounds without differentiating a nonsmooth representative.
The scalar block is ordinary -d_A* and the two-form block is (d_A b + DVhat b)+.
Only this combined two-form block is required in the weighted target. -/
def DerivativeCoreGraph (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side)) :
    Set (S.Configuration × SourceSpace S × TargetSpace S) :=
  {auv | ∃ (a : ConnectionCore S) (b : InputCore S)
      (u0 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 0 (S.order-1))
      (u2 : ASDDomains.Sobolev S.bundle S.adjoint S.atlas S.metricData.metric S.measure
        S.reference.val.val S.nativeAdjoint 2 (S.order-1))
      (r0 : ASDAdjoint.CovariantTensor S.bundle 0)
      (r2 : ASDAdjoint.CovariantTensor S.bundle 2)
      (F dW : ASDClosedGraph.TwoForm S.bundle),
    auv.1 = ASDDomains.ofCore S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 (S.order-1) a ∧
    auv.2.1 = ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 1 S.order b ∧
    auv.2.2 = WithLp.toLp 2 (u0.val,u2.val) ∧
    auv.2.2 ∈ ASDLinearization.TargetSet S.bundle S.adjoint S.atlas S.metricData.metric
      S.measure S.reference S.nativeAdjoint S.order ∧
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 0 (S.order-1) S.weight u0 r0 ∧
    ASDDomains.PhysicalRealization S.bundle S.adjoint S.atlas S.metricData.metric S.measure
      S.reference.val.val S.nativeAdjoint 2 (S.order-1) S.weight u2 r2 ∧
    ASDLinearization.ExteriorDerivativeRepresents S.bundle S.adjoint S.metricData.metric
      S.measure S.reference S.nativeAdjoint a.val.val
      (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order S.weight b) F ∧
    LiftDerivativeRepresents S P V a.val.val
      (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
        S.measure S.reference S.nativeAdjoint S.order S.weight b) dW ∧
    (∀ᵐ q ∂S.measure, ∀ z : S.bundle.Fiber q,
      ASDAdjoint.AdjointFiber.toEnd _ (r0 q (fun i => Fin.elim0 i)) z =
        ASDLinearization.negativeCodifferentialAction S.bundle S.adjoint S.metricData.metric
          S.reference S.nativeAdjoint a.val.val
          (ASDLinearization.physicalVariation S.bundle S.adjoint S.atlas S.metricData.metric
            S.measure S.reference S.nativeAdjoint S.order S.weight b) q z) ∧
    (∀ᵐ q ∂S.measure, r2 q =
      (ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (F+dW) q).toContinuousMultilinearMap)}

/-- Closure is taken on the actual original background and both fixed jet
carriers, not on arbitrary operators or gauge orbits. Its comparison with the
original differentiable perturbed PDE is an explicit remaining theorem. -/
def ClosedDerivativeGraph (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side)) :=
  closure (DerivativeCoreGraph S P V)

def DerivativeGraphAt (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side)) (a : S.Configuration) :
    Set (SourceSpace S × TargetSpace S) :=
  {uv | (a,uv) ∈ ClosedDerivativeGraph S P V}

/-- Exact full-domain bounded realization of the canonical combined graph.
Fredholmness is deliberately separate from this geometric equality. -/
def DerivativeRealizes (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side)) (a : S.Configuration)
    (X : Submodule ℝ (SourceSpace S)) (Y : Submodule ℝ (TargetSpace S))
    (L : X →L[ℝ] Y) : Prop :=
  (X : Set (SourceSpace S)) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order ∧
  (Y : Set (TargetSpace S)) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
    S.metricData.metric S.measure S.reference S.nativeAdjoint S.order ∧
  IsClosed (X : Set (SourceSpace S)) ∧ IsClosed (Y : Set (TargetSpace S)) ∧
  range (fun x : X => ((x : SourceSpace S),((L x : Y) : TargetSpace S))) =
    DerivativeGraphAt S P V a

/-- Actual index of the combined ordinary gauge-fixed perturbation derivative,
not the unperturbed index and not a caller-supplied expected-index label. -/
def IndexRelation (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side)) (a : S.Configuration) (i : ℤ) : Prop :=
  ∃ (X : Submodule ℝ (SourceSpace S)) (Y : Submodule ℝ (TargetSpace S))
    (L : X →L[ℝ] Y), DerivativeRealizes S P V a X Y L ∧ L.IsFredholm ∧ L.index = i

/-- Explicit deformation comparison output; it is not used as a definition of
perturbed index. Thus the actual perturbation derivative must first be realized. -/
def IndexStabilityGoal (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side)) : Prop :=
  ∀ (a : S.Configuration) (i : ℤ), IndexRelation S P V a i ↔ S.IndexRelation a i

/-- An index cannot be changed by choosing another realization of the SAME
canonical ordinary graph. This is a logical operator-uniqueness lemma, not a
Fredholm existence or index-formula theorem. -/
theorem originalIndexRelation_unique (a : S.Configuration) (i j : ℤ)
    (hi : S.IndexRelation a i) (hj : S.IndexRelation a j) : i = j := by
  rcases hi with ⟨⟨b,hb⟩,hi⟩
  rcases hj with ⟨_,hj⟩
  rcases hi b hb with ⟨X,Y,L,hL,_,hi⟩
  rcases hj b hb with ⟨X',Y',L',hL',_,hj⟩
  rcases hL with ⟨hX,hY,_,_,hgraph⟩
  rcases hL' with ⟨hX',hY',_,_,hgraph'⟩
  have hx : X = X' := SetLike.coe_injective (hX.trans hX'.symm)
  subst X'
  have hy : Y = Y' := SetLike.coe_injective (hY.trans hY'.symm)
  subst Y'
  have hl : L = L' := by
    apply ContinuousLinearMap.ext
    intro x
    have hm : ((x : ASDLinearization.SourceSpace S.measure S.order),
        ((L x : Y) : ASDLinearization.TargetSpace S.measure S.order)) ∈
        range (fun z : X => ((z : ASDLinearization.SourceSpace S.measure S.order),
          ((L' z : Y) : ASDLinearization.TargetSpace S.measure S.order))) := by
      rw [hgraph', ← hgraph]
      exact ⟨x,rfl⟩
    rcases hm with ⟨y,hyx⟩
    have hxy : y = x := Subtype.ext (congrArg Prod.fst hyx)
    subst y
    exact Subtype.ext (congrArg Prod.snd hyx).symm
  subst L'
  exact hi.symm.trans hj

/-- This is the exact scalar-block emptiness statement, about actual perturbed
configurations and their actual operator index, not an assigned zero count. -/
def ReducibleIndexZeroEmptyGoal (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side)) : Prop :=
  ∀ a : S.Configuration, S.Reducible a → ¬ IndexRelation S P V a 0

/-- The all-configuration topological lower bound and the actual perturbation
index comparison imply scalar-block emptiness. Unperturbed ASD classification
alone is not accepted as either premise. -/
theorem reducibleIndexZeroEmpty_of_lower_and_stability (P : Data K)
    (V : ∀ side, SmoothGradientOutput nu (P.family side))
    (hlower : ∀ a : S.Configuration, S.Reducible a →
      ∃ i : ℤ, S.IndexRelation a i ∧ 1 ≤ i)
    (hstable : IndexStabilityGoal S P V) : ReducibleIndexZeroEmptyGoal S P V := by
  intro a ha hzero
  obtain ⟨i,hi,hpos⟩ := hlower a ha
  have hz : S.IndexRelation a 0 := (hstable a 0).mp hzero
  have heq := originalIndexRelation_unique S a i 0 hi hz
  omega

end FixedBundle
end KnotHolonomy.FullContracts20261013.CobordismPerturbations


