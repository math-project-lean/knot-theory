import KnotHolonomy.FullContracts20261013.ASDWeightedGauge
import KnotHolonomy.ContractRevision20261021.ASDClosedGraph

/-!
E21 CANDIDATE: actual Borel-coordinate carrier migration from KnotHolonomy.FullContracts20261013.ASDWeightedGauge.
All original files remain unchanged. Physical geometry, covariant derivative,
curvature, and scalar weight convention are retained. No analytic output is an
input field, and this declaration module proves no Fredholm or index theorem.
See DEFINITION_MIGRATION_E21.json for the original source hash and exact scope.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators
namespace KnotHolonomy.ContractRevision20261021.ASDWeightedGauge
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)
export KnotHolonomy.FullContracts20261013.ASDWeightedGauge (OriginalTotal EndModel EndFiber EndGeometry
  EndGeometryGoal ContinuousGauge EndSection SmoothEndSection NativeEndConnection
  NativeEndConnectionGoal gaugeTensor OrbifoldSmoothGaugeInChart OrbifoldSmoothGauge
  endCoefficientDimension endCoefficientBasis)
namespace ContinuousGauge
export KnotHolonomy.FullContracts20261013.ASDWeightedGauge.ContinuousGauge
  (forward backward ofSmooth identity minusIdentity inverse compose)
end ContinuousGauge
variable (H : EndGeometry E)

variable {ν : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E ν omega)
  (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G)
  (Aref : E.NativeConnection) (DE : NativeEndConnection E H Aref) (m : ℕ)

/-- Positive derivative orders only. In particular the identity gauge is not
excluded by an artificial global zeroth-order L2 term on infinite cylinders. -/
def SmoothCore : Type _ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    {u : ASDConfiguration.SmoothGauge E //
       OrbifoldSmoothGauge E atlas u ∧
       KnotHolonomy.ContractRevision20261021.CovariantSobolev.SmoothTensor EndModel
         (gaugeTensor E (ContinuousGauge.ofSmooth E u)) ∧
       ∀ j : Fin m, MemLp
         (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet EndModel g DE.val endCoefficientBasis (fun _ => 1)
           (gaugeTensor E (ContinuousGauge.ofSmooth E u)) (j.val + 1)) 2 μ}
abbrev PositiveJetSpace : Type _ := by
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    PiLp 2 (fun j : Fin m =>
      Lp (KnotHolonomy.ContractRevision20261021.CovariantSobolev.JetValue (n := 4) (r := endCoefficientDimension) 0 (j.val + 1)) 2 μ)
def positiveJetMap (u : SmoothCore E H atlas g μ Aref DE m) : PositiveJetSpace μ m := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    WithLp.toLp 2 fun j => (u.property.2.2 j).toLp
       (KnotHolonomy.ContractRevision20261021.CovariantSobolev.weightedJet EndModel g DE.val endCoefficientBasis (fun _ => 1)
         (gaugeTensor E (ContinuousGauge.ofSmooth E u.val)) (j.val + 1))
def coreGraphMap (u : SmoothCore E H atlas g μ Aref DE m) :
    ContinuousGauge E × PositiveJetSpace μ m :=
  (ContinuousGauge.ofSmooth E u.val,positiveJetMap E H atlas g μ Aref DE m u)

/-- This closes one gauge's derivative graph, not any orbit of connections. -/
def GaugeJetSet : Set (ContinuousGauge E × PositiveJetSpace μ m) :=
  closure (range (coreGraphMap E H atlas g μ Aref DE m))

abbrev Gauge := ↥(GaugeJetSet E H atlas g μ Aref DE m)

def gaugeMap (u : Gauge E H atlas g μ Aref DE m) : ContinuousGauge E := u.val.1

/-- Actual local weak tensor jets, with no global L2 requirement at order zero. -/
abbrev WeakJets := KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakJetFamily (n := 4) (V := EndFiber E) 0 m

/-- Each derivative is identified by the fixed chartwise integration-by-parts
operator, and every positive jet is the same L2 class stored in the carrier. -/
def WeakJetRealization (u : ContinuousGauge E) (jets : PositiveJetSpace μ m)
    (T : WeakJets E m) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    T 0 = gaugeTensor E u ∧
     (∀ j : Fin m, KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.WeakCovariantDerivative EndModel g DE.val
       endCoefficientBasis (T j.castSucc) (T j.succ)) ∧
     ∀ j : Fin m,
       (KnotHolonomy.ContractRevision20261021.CovariantWeakSobolev.weightedTensor EndModel g endCoefficientBasis (fun _ => 1)
         (T j.succ)) =ᵐ[μ] (jets j)
/-- Exact comparison target with original positive-order maximal weak admission.
This is an OUTPUT; the closed core has not been declared equal to it. -/
def OriginalWeakDomainAgreementGoal : Prop :=
  ∀ (u : ContinuousGauge E) (jets : PositiveJetSpace μ m),
    (u,jets) ∈ GaugeJetSet E H atlas g μ Aref DE m ↔
      ∃ T : WeakJets E m, WeakJetRealization E H g μ Aref DE m u jets T

def GaugeJetFaithfulGoal : Prop :=
  Function.Injective (gaugeMap E H atlas g μ Aref DE m)

/-- All three targets concern literal pointwise automorphisms. No group
instance on the Sobolev carrier is fabricated before these outputs. -/
def GroupAdmissionGoal : Prop :=
  4 ≤ m → (∃ u : Gauge E H atlas g μ Aref DE m,
    gaugeMap E H atlas g μ Aref DE m u = ContinuousGauge.identity E) ∧
  (∀ u : Gauge E H atlas g μ Aref DE m,
    ∃ v : Gauge E H atlas g μ Aref DE m,
      gaugeMap E H atlas g μ Aref DE m v =
        ContinuousGauge.inverse E (gaugeMap E H atlas g μ Aref DE m u)) ∧
  (∀ u v : Gauge E H atlas g μ Aref DE m,
    ∃ w : Gauge E H atlas g μ Aref DE m,
      gaugeMap E H atlas g μ Aref DE m w = ContinuousGauge.compose E
        (gaugeMap E H atlas g μ Aref DE m u) (gaugeMap E H atlas g μ Aref DE m v))

variable (J : ASDAdjoint.Geometry E)
  (Asu : ASDConfiguration.SmoothSU2Connection E)
  (DA : ASDAdjoint.NativeAdjointConnection E J Asu.val.val)
  (DEsu : NativeEndConnection E H Asu.val.val)
  (phi : ASDGeometry.Complement G → ℝ)

/-- Literal weak intertwining for A0+a and A0+b:
(∇A0 u)(v)s + b(v)(u s) = u(a(v)s).
The derivative comes from a full actual weak-jet realization, never fderiv
applied to a nonsmooth representative. -/
def Intertwines (u : Gauge E H atlas g μ Asu.val.val DEsu m)
    (a b : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Configuration E J atlas g μ Asu DA m) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI := J.fiberBundle
  letI := J.vectorBundle
  letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    ∃ (aa bb : ASDAdjoint.CovariantTensor E 1) (T : WeakJets E m),
       KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Asu.val.val DA 1 (m - 1) phi a aa ∧
       KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Asu.val.val DA 1 (m - 1) phi b bb ∧
       WeakJetRealization E H g μ Asu.val.val DEsu m u.val.1 u.val.2 T ∧
       0 < m ∧ ∀ (hm : 0 < m), ∀ᵐ q ∂μ,
         ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
           ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ q (fun _ => v)) s +
             ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) (u.val.1.map q s) =
           u.val.1.map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) s)
def Equivalent (a b : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Configuration E J atlas g μ Asu DA m) : Prop :=
  ∃ u : Gauge E H atlas g μ Asu.val.val DEsu m,
    Intertwines E H atlas g μ m J Asu DA DEsu phi u a b

/-- The explicit coequalizer of the actual weak intertwining relation.
Until OrbitEquivalenceGoal is proved this is only the generated equivalence
quotient, and must not be reported as a proved original gauge-orbit moduli. -/
abbrev ConfigurationCoequalizer :=
  Quot (Equivalent E H atlas g μ m J Asu DA DEsu phi)

def OrbitEquivalenceGoal : Prop :=
  Equivalence (Equivalent E H atlas g μ m J Asu DA DEsu phi)

/-- The original unweighted configuration admission of Imori 2.7 is phi=1.
Its full action-preservation/uniqueness remains an output theorem. -/
def OriginalActionGoal : Prop :=
  4 ≤ m → ∀ (u : Gauge E H atlas g μ Asu.val.val DEsu m)
    (a : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Configuration E J atlas g μ Asu DA m),
    ∃! b : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Configuration E J atlas g μ Asu DA m,
      Intertwines E H atlas g μ m J Asu DA DEsu (fun _ => 1) u a b

/-- Gauge invariance of the concrete closed-graph ASD equation is not assumed. -/
def ASDInvariantGoal : Prop :=
  ∀ (a b : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Configuration E J atlas g μ Asu DA m),
    Equivalent E H atlas g μ m J Asu DA DEsu phi a b →
      (KnotHolonomy.ContractRevision20261021.ASDClosedGraph.IsSolution E J atlas g μ Asu DA m phi a ↔
        KnotHolonomy.ContractRevision20261021.ASDClosedGraph.IsSolution E J atlas g μ Asu DA m phi b)

/-- Same explicit relation, restricted to actual solutions; no closure of orbits. -/
abbrev ModuliCoequalizer :=
  Quot (fun a b : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Solution E J atlas g μ Asu DA m phi =>
    Equivalent E H atlas g μ m J Asu DA DEsu phi a.val b.val)


/-- These aliases pin the ORIGINAL nonlinear domain/equation to phi=1.
The exponential end rescaling is reserved for the deformation index domain. -/
abbrev OriginalConfiguration := KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Configuration E J atlas g μ Asu DA m
abbrev OriginalSolution := KnotHolonomy.ContractRevision20261021.ASDClosedGraph.Solution E J atlas g μ Asu DA m (fun _ => 1)
abbrev OriginalModuliCoequalizer :=
  ModuliCoequalizer E H atlas g μ m J Asu DA DEsu (fun _ => 1)

/-- The actual stabilizer relation on the unweighted original configuration. -/
def Stabilizes (u : Gauge E H atlas g μ Asu.val.val DEsu m)
    (a : OriginalConfiguration E atlas g μ m J Asu DA) : Prop :=
  Intertwines E H atlas g μ m J Asu DA DEsu (fun _ => 1) u a a

/-- Exactly the two global central bundle maps. No adjoint representation is
used here, so +identity and -identity are not silently identified. -/
def IsCentral (u : Gauge E H atlas g μ Asu.val.val DEsu m) : Prop :=
  gaugeMap E H atlas g μ Asu.val.val DEsu m u = ContinuousGauge.identity E ∨
  gaugeMap E H atlas g μ Asu.val.val DEsu m u = ContinuousGauge.minusIdentity E

/-- Genuine reducibility means a noncentral actual Sobolev stabilizer.
No smooth parallel projection or line decomposition is assumed. -/
def Reducible (a : OriginalConfiguration E atlas g μ m J Asu DA) : Prop :=
  ∃ u : Gauge E H atlas g μ Asu.val.val DEsu m,
    Stabilizes E H atlas g μ m J Asu DA DEsu u a ∧
    gaugeMap E H atlas g μ Asu.val.val DEsu m u ≠ ContinuousGauge.identity E ∧
    gaugeMap E H atlas g μ Asu.val.val DEsu m u ≠ ContinuousGauge.minusIdentity E

def Irreducible (a : OriginalConfiguration E atlas g μ m J Asu DA) : Prop :=
  ¬ Reducible E H atlas g μ m J Asu DA DEsu a

/-- Regularity/classification comparison with the genuine smooth parallel
rank-one projection criterion, for the SAME actual native connection. -/
def SmoothReducibilityComparisonGoal : Prop :=
  4 ≤ m → ∀ (A : ASDConfiguration.SmoothSU2Connection E)
    (u : OriginalConfiguration E atlas g μ m J Asu DA)
    (a : ASDAdjoint.CovariantTensor E 1),
    KnotHolonomy.ContractRevision20261021.ASDDomains.PhysicalRealization E J atlas g μ Asu.val.val DA 1 (m - 1)
      (fun _ => 1) u a →
    A.val.val = ASDAdjoint.addToConnection E Asu.val.val a →
      (Reducible E H atlas g μ m J Asu DA DEsu u ↔ ASDConfiguration.IsReducible E A)


#print axioms SmoothCore
#print axioms Gauge
#print axioms Reducible
end KnotHolonomy.ContractRevision20261021.ASDWeightedGauge
