import KnotHolonomy.FullContracts20261013.ASDConfiguration
import KnotHolonomy.FullContracts20261013.ASDAdjoint
import KnotHolonomy.FullContracts20261013.BoundaryModel

/-!
Actual model-connection requirements on the fixed completed bundle.  Boundary
connections are literal original three-dimensional connections in the prescribed
end framings.  The normal model is the specified cutoff angular connection and
a genuine smooth rank-one reduction on a neighborhood of the singular surface.
These geometric constructions are OUTPUTS; no Fredholm or ASD statement is a
field. In particular an arbitrary smooth reference is not silently substituted
for the prescribed boundary and normal model.
-/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDReference
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)
abbrev BoundaryConnections := (side : Bool) →
  KnotHolonomy.ProofContracts20261013.ModuliSmoothComplement.Connection
    (ASDGeometry.endKnot (K := K) side)

open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development
open SphereIntegration SingularAnalysis.FixedCone
open KnotHolonomy.Analysis.SU2AngularConnection

/-- Literal diagonal generator in the prescribed original SU(2) convention. -/
abbrev boundaryGenerator := BoundaryModel.generator

/-- Precisely specified MODEL boundary representatives. After the original
radius-preserving cover and the original killing gauge, the normal components
vanish and the remaining smooth diagonal longitude coefficient is independent
of the normal variable. This keeps that coefficient, instead of replacing the
full retained reference by its radial singular term. A general completed
critical class must first be given such a representative by a separate gauge
fixing/regularity output; this is not asserted for every smooth connection. -/
def BoundaryNormalForm (nu ell : ℕ) (B : BoundaryConnections (K := K)) : Prop :=
  ∀ side : Bool, BoundaryModel.NormalForm (ASDGeometry.endKnot (K := K) side) nu ell (B side)

/-- The already fixed actual end framing, applied to a physical fiber vector. -/
def endCoefficient (side : Bool) (q : ASDGeometry.Complement G) (v : E.Fiber q) :
    SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    if side then (E.outer ⟨q.val,v⟩).2 else (E.inner ⟨q.val,v⟩).2

/-- This extension is used only at points off the surface, where the end inclusion
has an open neighborhood in the complement. No differentiability across the
singular knot is claimed. -/
def endSection (side : Bool) (s : ASDConfiguration.Section E)
    (p : UnitS3 × Completion.PositiveTime) : SU2Model := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact if hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)
    then endCoefficient E side (ASDGeometry.endPoint G side p hp)
      (s (ASDGeometry.endPoint G side p hp)) else 0

/-- Exact pullback connection on both product ends, with zero temporal component.
The outer and inner coordinates here are outward r; signed t is fixed separately
by ASDGeometry.signedEndTime and must be used in cylinder index comparisons. -/
def EndReferenceCondition (B : BoundaryConnections (K := K))
    (A : ASDConfiguration.SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ (side : Bool) (s : ASDConfiguration.Section E),
      ASDConfiguration.SmoothSection E s →
      ∀ (p : UnitS3 × Completion.PositiveTime) (ht : 1 < p.2.val)
        (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
        endCoefficient E side (ASDGeometry.endPoint G side p hp)
          (A.val.val s (ASDGeometry.endPoint G side p hp)
            (ASDGeometry.endVector G side p hp v)) =
        mvfderiv Completion.ambientEndModel (endSection E side s) p v +
          WithLp.toLp 2 (fun i => ∑ j : Fin 2,
            ((B side).val (ASDGeometry.endBoundaryPoint G side p hp)
              (ASDGeometry.endSpatialVector G side p hp v)) i j *
            endSection E side s p j)

/-- A genuine normal reduction of the ACTUAL smooth bundle, only on a
neighborhood of the surface. It does not require the entire rank-two bundle to
split. The projection equations define a Hermitian line subbundle geometrically. -/
structure NormalReduction where
  neighborhood : TopologicalSpace.Opens (Completion.Ambient d)
  contains_surface : range (Completion.surfaceMap d) ⊆ neighborhood
  projection : ∀ q : neighborhood, E.AmbientFiber q.val →L[ℂ] E.AmbientFiber q.val
  idempotent : ∀ q v, projection q (projection q v) = projection q v
  hermitian : ∀ q v w, inner ℂ (projection q v) w = inner ℂ v (projection q w)
  rank_one : ∀ q, Module.finrank ℂ (LinearMap.range (projection q).toLinearMap) = 1
  smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := E.bundle.normedFiber
    letI := E.bundle.totalTopology
    letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
    letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
    let inc : C(neighborhood,Completion.Ambient d) := ⟨Subtype.val,continuous_subtype_val⟩
    letI := FiberBundle.pullback (F := SU2Model) (E := E.AmbientFiber) inc
    letI := FiberBundle.chartedSpace (B := neighborhood) (HB := Model 4)
      (F := SU2Model) (E := ((inc : neighborhood → Completion.Ambient d) *ᵖ E.AmbientFiber))
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,SU2Model))
    ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
    (fun z : TotalSpace SU2Model
        ((⟨Subtype.val,continuous_subtype_val⟩ : C(neighborhood,Completion.Ambient d)) *ᵖ
          E.AmbientFiber) =>
      (⟨z.proj,projection z.proj z.snd⟩ : TotalSpace SU2Model
        ((⟨Subtype.val,continuous_subtype_val⟩ : C(neighborhood,Completion.Ambient d)) *ᵖ
          E.AmbientFiber)))

/-- The actual diagonal infinitesimal generator i(2P-Id). Its trace and
skew-Hermitian properties follow from the preceding projection equations. -/
def residueAction (R : NormalReduction E) (q : R.neighborhood)
    (v : E.AmbientFiber q.val) : E.AmbientFiber q.val := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    Complex.I • ((2 : ℂ) • R.projection q v - v)

/-- An actual smooth native connection on the completed nonsingular bundle. -/
abbrev AmbientConnection := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    CovariantDerivative (𝓡 4) SU2Model E.AmbientFiber

def SmoothAmbientSection (s : ∀ q : Completion.Ambient d, E.AmbientFiber q) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := E.bundle.normedFiber
  letI := E.bundle.totalTopology
  letI : ∀ q, TopologicalSpace (E.AmbientFiber q) := fun q => inferInstance
  letI : FiberBundle SU2Model E.AmbientFiber := E.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  exact
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
      (fun q => (⟨q,s q⟩ : TotalSpace SU2Model E.AmbientFiber))

/-- Literal complex, Hermitian and determinant compatibility on the same
ambient bundle. This is geometric connection data, not an ASD conclusion. -/
def AmbientSU2Condition (Abar : AmbientConnection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (∀ (f : Completion.Ambient d → ℂ)
        (s : ∀ q : Completion.Ambient d, E.AmbientFiber q),
      ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f → SmoothAmbientSection E s →
      ∀ (q : Completion.Ambient d) (v : TangentSpace (𝓡 4) q),
        Abar (fun p => f p • s p) q v =
          f q • Abar s q v + (mvfderiv (𝓡 4) f q v) • s q) ∧
    (∀ s t : ∀ q : Completion.Ambient d, E.AmbientFiber q,
      SmoothAmbientSection E s → SmoothAmbientSection E t →
      ∀ (q : Completion.Ambient d) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun p => inner ℂ (s p) (t p)) q v =
          inner ℂ (Abar s q v) (t q) + inner ℂ (s q) (Abar t q v)) ∧
    (∀ s t : ∀ q : Completion.Ambient d, E.AmbientFiber q,
      SmoothAmbientSection E s → SmoothAmbientSection E t →
      ∀ (q : Completion.Ambient d) (v : TangentSpace (𝓡 4) q),
        mvfderiv (𝓡 4) (fun p => E.bundle.determinant p ![s p,t p]) q v =
          E.bundle.determinant q ![Abar s q v,t q] +
            E.bundle.determinant q ![s q,Abar t q v])

/-- Extension by zero is only differentiated at interior neighborhood points.
It is not asserted smooth on the boundary of that neighborhood. -/
def projectedSection (R : NormalReduction E)
    (s : ∀ q : Completion.Ambient d, E.AmbientFiber q)
    (q : Completion.Ambient d) : E.AmbientFiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact if hq : q ∈ R.neighborhood then R.projection ⟨q,hq⟩ (s q) else 0

def ParallelReduction (R : NormalReduction E) (Abar : AmbientConnection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∀ (s : ∀ q : Completion.Ambient d, E.AmbientFiber q), SmoothAmbientSection E s →
      ∀ (q : R.neighborhood) (v : TangentSpace (𝓡 4) q.val),
        Abar (projectedSection E R s) q.val v = R.projection q (Abar s q.val v)

/-- The geometric orbifold atlas is pinned to the same normal charts, and its
first complex coordinate is precisely the singular reduction line. The actual
killing frame may rotate diagonally, but may not select an unrelated line. -/
def AtlasReductionCondition {nu : ℕ} {omega : ℝ}
    (D : ASDGeometry.MetricData G) (R : NormalReduction E)
    (atlas : ASDAdjoint.OrbifoldAtlas E nu omega) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    (∀ s, (atlas.charts s).chart = D.normalCharts s) ∧
    ∀ (s : Completion.Surface d)
      (z : ASDAdjoint.OffAxisSource (G := G) nu (atlas.charts s).chart)
      (hq : (ASDAdjoint.coverPoint nu (atlas.charts s).chart z).val ∈ R.neighborhood)
      (v : E.Fiber (ASDAdjoint.coverPoint nu (atlas.charts s).chart z)),
      (atlas.charts s).unitaryFrame z
        (R.projection ⟨(ASDAdjoint.coverPoint nu (atlas.charts s).chart z).val,hq⟩ v) =
      WithLp.toLp 2 (fun i => if i = 0 then (atlas.charts s).unitaryFrame z v 0 else 0)

/-- The reference is a restriction of the specified genuine smooth ambient
connection plus the actual normal angular singularity. This ties the smooth
extension used for characteristic numbers to the same physical connection. -/
def NormalReferenceEquation (R : NormalReduction E) (omega : ℝ)
    (eta : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (Abar : AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  classical
  exact ∀ (s : ∀ q : Completion.Ambient d, E.AmbientFiber q), SmoothAmbientSection E s →
    ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
      (show E.AmbientFiber q.val from A.val.val (fun p => s p.val) q v) =
        Abar s q.val (mfderiv (𝓡 4) (𝓡 4)
          (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v) -
        (if hq : q.val ∈ R.neighborhood then
          (omega * eta q v) • residueAction E R ⟨q.val,hq⟩ (s q.val) else 0)

/-- Literal cutoff and normal connection convention. The angular component is
dtheta plus the supplied geometric normal-circle connection, in the very same
geodesic-radius charts used for the cone metric. -/
def AngularModelCondition (D : ASDGeometry.MetricData G) (R : NormalReduction E)
    (cutoff : ℝ → ℝ)
    (eta : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ((R.neighborhood : Set (Completion.Ambient d)) ⊆
      ⋃ s : Completion.Surface d, (D.normalCharts s).chart.target) ∧
    ContDiff ℝ ∞ cutoff ∧
    (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, 0 ≤ x → x ≤ r → cutoff x = 1) ∧
    (∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, r ≤ x → cutoff x = 0) ∧
    (∀ q : ASDGeometry.Complement G, q.val ∉ R.neighborhood → eta q = 0) ∧
    ∀ (s : Completion.Surface d) (z : Model 4)
      (hz : z ∈ (D.normalCharts s).chart.source)
      (hn : ¬ (z 2 = 0 ∧ z 3 = 0)) (v : Model 4),
      eta (ASDGeometry.normalChartPoint G (D.normalCharts s) z hz hn)
        (ASDGeometry.normalChartVector G (D.normalCharts s) z hz hn v) =
      cutoff (ASDGeometry.normalRadius z) *
        (ASDGeometry.angularCoefficient z v +
          D.normalConnections s (ASDGeometry.baseCoordinates z) (ASDGeometry.baseCoordinates v))

/-- Feasibility predicate for FIXED local geometric data and boundary connections.
It is not a universal existence assertion for arbitrary MetricData or arbitrary
smooth B. The actual construction must choose compatible data jointly, and its
boundary inputs must be the specified original admissible connections.
Additional relative framing/characteristic integrality theorems remain separate. -/
def ReferenceExistenceGoal (D : ASDGeometry.MetricData G) (omega : ℝ)
    (B : BoundaryConnections (K := K)) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∃ (R : NormalReduction E) (cutoff : ℝ → ℝ)
      (eta : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E),
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      AmbientSU2Condition E Abar ∧
      ParallelReduction E R Abar ∧
      AngularModelCondition E D R cutoff eta ∧
      NormalReferenceEquation E R omega eta Abar A ∧ EndReferenceCondition E B A

/-- Exact joint geometric construction target, including the SAME reference,
metric, volume, normal reduction and orbifold atlas used by Sobolev modules.
No assertion is made here that this holds for arbitrary boundary B: the final
construction theorem quantifies over its precisely specified admissible end
inputs. In particular this predicate is not itself an input certificate of
Fredholmness, moduli regularity or an ASD solution. -/
def JointReferenceExistenceGoal (nu : ℕ) (omega : ℝ)
    (B : BoundaryConnections (K := K)) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    ∃ (D : ASDGeometry.MetricData G) (mu : ASDGeometry.VolumeMeasure G)
      (R : NormalReduction E) (cutoff : ℝ → ℝ)
      (eta : (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (Abar : AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E)
      (J : ASDAdjoint.Geometry E)
      (Dref : ASDAdjoint.NativeAdjointConnection E J A.val.val)
      (atlas : ASDAdjoint.OrbifoldAtlas E nu omega),
      ASDGeometry.MetricConditions G nu D ∧
      ASDGeometry.MetricVolumeCondition G D.metric mu ∧
      CovariantDerivative.ContMDiffCovariantDerivative Abar ∞ ∧
      AmbientSU2Condition E Abar ∧
      ParallelReduction E R Abar ∧ AngularModelCondition E D R cutoff eta ∧
      NormalReferenceEquation E R omega eta Abar A ∧ EndReferenceCondition E B A ∧
      AtlasReductionCondition E D R atlas ∧
      ∀ s : Completion.Surface d,
        ∃ C : Model 4 → Model 4 →L[ℝ] ASDAdjoint.AdjointModel →L[ℝ] ASDAdjoint.AdjointModel,
          ASDAdjoint.CoverConnectionCondition E (atlas.charts s) J A.val.val Dref C

/-- The actual model-reference construction is asked only for the explicitly
normal-form boundary representatives at the SAME compatible cover integer.
The interval and denominator hypotheses are actual geometric parameters, not
analytic conclusions. No existence result is proved by this declaration. -/
def ModelReferenceConstructionGoal (nu ell : ℕ) (omega : ℝ) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact
    0 < nu → 0 < omega → omega < 1 / 2 → (nu : ℝ) * omega = ell →
      ∀ B : BoundaryConnections (K := K), BoundaryNormalForm nu ell B →
        JointReferenceExistenceGoal E nu omega B

end KnotHolonomy.FullContracts20261013.ASDReference
