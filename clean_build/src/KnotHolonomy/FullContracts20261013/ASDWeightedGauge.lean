import KnotHolonomy.FullContracts20261013.ASDClosedGraph
import Mathlib.Topology.CompactOpen

/-!
Four-dimensional gauge admission on the original completed pair.
The group in Imori 2.7 requires orders 1,...,m in global L2, not order zero.
We retain the actual continuous SU(2) bundle automorphism and its positive jets.
The closed set below closes the graph of orbifold-smooth gauge jets, NEVER an
orbit. Agreement with the original weak derivative domain, closure under group
operations, and the well-defined gauge action are separate output obligations.
-/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.FullContracts20261013.ASDWeightedGauge
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open ASDSectors
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

abbrev OriginalTotal := TotalSpace SU2Model E.Fiber
abbrev EndModel := ASDAdjoint.FrobeniusEnd SU2Model
abbrev EndFiber (q : ASDGeometry.Complement G) := ASDAdjoint.FrobeniusEnd (E.Fiber q)

/-- Canonical Hom-bundle topology transported along the identity on actual
endomorphisms. The fiber norm is the already fixed normalized trace norm. -/
instance endTotalTopology : TopologicalSpace (TotalSpace EndModel (EndFiber E)) :=
  TopologicalSpace.induced
    (fun p : TotalSpace EndModel (EndFiber E) =>
      (⟨p.proj, ASDAdjoint.FrobeniusEnd.toEnd _ p.snd⟩ :
        TotalSpace ASDAdjoint.EndModel (ASDAdjoint.EndFiber E))) inferInstance

/-- Only native geometric structure on the predetermined endomorphism bundle.
Every frame is tied to literal conjugation in the actual Hermitian rank-two
bundle; no analytic estimate, gauge closure or solution is a field. -/
structure EndGeometry where
  [fiberBundle : FiberBundle EndModel (EndFiber E)]
  [vectorBundle : VectorBundle ℝ EndModel (EndFiber E)]
  [smoothBundle : letI := G.ambientCharts
    letI := G.ambientManifold
    ContMDiffVectorBundle ∞ EndModel (EndFiber E) (𝓡 4)]
  inclusion_smooth : letI := G.ambientCharts
    letI := G.ambientManifold
    letI := smoothBundle
    ContMDiff ((𝓡 4).prod 𝓘(ℝ,EndModel))
    ((𝓡 4).prod 𝓘(ℝ,SU2Model →L[ℝ] SU2Model)) ∞
    (fun p : TotalSpace EndModel (EndFiber E) =>
      (⟨p.proj,(ASDAdjoint.FrobeniusEnd.toEnd _ p.snd).restrictScalars ℝ⟩ :
        TotalSpace (SU2Model →L[ℝ] SU2Model) (fun q => E.Fiber q →L[ℝ] E.Fiber q)))
  unitaryFrame : ∀ (a q : ASDGeometry.Complement G),
    q ∈ (trivializationAt EndModel (EndFiber E) a).baseSet →
      E.Fiber q ≃ₗᵢ[ℂ] SU2Model
  frame_conjugation : ∀ (a q : ASDGeometry.Complement G)
      (hq : q ∈ (trivializationAt EndModel (EndFiber E) a).baseSet)
      (T : EndFiber E q),
    ASDAdjoint.FrobeniusEnd.toEnd _
      ((trivializationAt EndModel (EndFiber E) a).continuousLinearEquivAt ℝ q hq T) =
        (unitaryFrame a q hq).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((ASDAdjoint.FrobeniusEnd.toEnd _ T).comp
            (unitaryFrame a q hq).symm.toContinuousLinearEquiv.toContinuousLinearMap)

def EndGeometryGoal : Prop := Nonempty (EndGeometry E)

/-- An actual bundle automorphism. Continuity is required for the total forward
and inverse maps. No global L2 condition is imposed on this order-zero object. -/
structure ContinuousGauge where
  map (q : ASDGeometry.Complement G) : E.Fiber q ≃L[ℂ] E.Fiber q
  hermitian : ∀ q v w,
    E.Hermitian q (map q v) (map q w) = E.Hermitian q v w
  determinant : ∀ q v w,
    E.Determinant q (map q v) (map q w) = E.Determinant q v w
  continuous : Continuous (fun z : OriginalTotal E =>
    (⟨z.proj,map z.proj z.snd⟩ : OriginalTotal E))
  inverse_continuous : Continuous (fun z : OriginalTotal E =>
    (⟨z.proj,(map z.proj).symm z.snd⟩ : OriginalTotal E))

namespace ContinuousGauge

def forward (u : ContinuousGauge E) : C(OriginalTotal E, OriginalTotal E) :=
  ⟨fun z => ⟨z.proj,u.map z.proj z.snd⟩,u.continuous⟩
def backward (u : ContinuousGauge E) : C(OriginalTotal E, OriginalTotal E) :=
  ⟨fun z => ⟨z.proj,(u.map z.proj).symm z.snd⟩,u.inverse_continuous⟩

/-- The topology is induced by the actual compact-open forward/inverse maps. -/
instance : TopologicalSpace (ContinuousGauge E) :=
  TopologicalSpace.induced (fun u : ContinuousGauge E => (forward E u,backward E u)) inferInstance

def ofSmooth (u : ASDConfiguration.SmoothGauge E) : ContinuousGauge E := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact {
    map := u.map
    hermitian := u.hermitian
    determinant := u.determinant
    continuous := u.smooth.continuous
    inverse_continuous := u.inverse_smooth.continuous
  }

def identity : ContinuousGauge E where
  map q := ContinuousLinearEquiv.refl ℂ (E.Fiber q)
  hermitian := by intros; rfl
  determinant := by intros; rfl
  continuous := continuous_id
  inverse_continuous := continuous_id


/-- Negation of the actual fibers is continuous in their original total topology. -/
lemma continuousTotalNeg : Continuous (fun z : OriginalTotal E =>
    (⟨z.proj,-z.snd⟩ : OriginalTotal E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(FiberBundle.continuous_proj SU2Model E.Fiber).continuousAt, ?_⟩
  let e := trivializationAt SU2Model E.Fiber x.proj
  have hx : x ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hc : ContinuousAt (fun z : OriginalTotal E => (e z).2) x :=
    (e.continuousAt hx).snd
  apply hc.neg.congr_of_eventuallyEq
  have hs : ∀ᶠ z : OriginalTotal E in 𝓝 x, z.proj ∈ e.baseSet :=
    ((e.open_baseSet.preimage (FiberBundle.continuous_proj SU2Model E.Fiber)).mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt SU2Model E.Fiber x.proj))
  filter_upwards [hs] with z hz
  exact (e.toPretrivialization.linear ℂ hz).map_neg z.snd

private lemma determinant_neg {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (D : W [⋀^Fin 2]→L[ℂ] ℂ) (v w : W) : D ![-v,-w] = D ![v,w] := by
  have h : ![-v,-w] = fun i => (-1 : ℂ) • ![v,w] i := by
    funext i
    fin_cases i <;> simp
  rw [h, D.map_smul_univ]
  simp

/-- The genuine second central gauge, retained separately from the identity. -/
def minusIdentity : ContinuousGauge E where
  map q := ContinuousLinearEquiv.neg ℂ
  hermitian := by
    intro q v w
    change inner ℂ (-v) (-w) = inner ℂ v w
    simp
  determinant := by
    letI := G.ambientCharts
    letI := G.ambientManifold
    intro q v w
    exact determinant_neg (E.bundle.determinant q.val) v w
  continuous := continuousTotalNeg E
  inverse_continuous := continuousTotalNeg E

def inverse (u : ContinuousGauge E) : ContinuousGauge E where
  map q := (u.map q).symm
  hermitian := by
    intro q v w
    simpa using (u.hermitian q ((u.map q).symm v) ((u.map q).symm w)).symm
  determinant := by
    intro q v w
    simpa using (u.determinant q ((u.map q).symm v) ((u.map q).symm w)).symm
  continuous := u.inverse_continuous
  inverse_continuous := u.continuous

/-- Literal pointwise composition, in the order u after v. -/
def compose (u v : ContinuousGauge E) : ContinuousGauge E where
  map q := (v.map q).trans (u.map q)
  hermitian := by
    intro q x y
    change E.Hermitian q (u.map q (v.map q x)) (u.map q (v.map q y)) = _
    rw [u.hermitian, v.hermitian]
  determinant := by
    intro q x y
    change E.Determinant q (u.map q (v.map q x)) (u.map q (v.map q y)) = _
    rw [u.determinant, v.determinant]
  continuous := u.continuous.comp v.continuous
  inverse_continuous := v.inverse_continuous.comp u.inverse_continuous

end ContinuousGauge

variable (H : EndGeometry E)

abbrev EndSection := ∀ q : ASDGeometry.Complement G, EndFiber E q

def SmoothEndSection (T : EndSection E) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  exact
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,EndModel)) ∞
       (fun q => (⟨q,T q⟩ : TotalSpace EndModel (EndFiber E)))
/-- Actual native commutator derivative on End(E), fixed by A0. Its existence
and smooth geometric construction are upstream outputs, not assumed analysis. -/
def NativeEndConnection (Aref : E.NativeConnection) : Type _ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  exact
    {D : CovariantDerivative (𝓡 4) EndModel (EndFiber E) //
       CovariantDerivative.ContMDiffCovariantDerivative D ∞ ∧
       ∀ (T : EndSection E) (s : ASDAdjoint.OriginalSection E),
         SmoothEndSection E H T → ASDAdjoint.SmoothOriginalSection E s →
         ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
           ASDAdjoint.FrobeniusEnd.toEnd _ (D T q v) (s q) =
             Aref (fun p => ASDAdjoint.FrobeniusEnd.toEnd _ (T p) (s p)) q v -
               ASDAdjoint.FrobeniusEnd.toEnd _ (T q) (Aref s q v)}
def NativeEndConnectionGoal (Aref : E.NativeConnection) : Prop :=
  Nonempty (NativeEndConnection E H Aref)

/-- The actual gauge itself as a zero-covariant tensor. -/
def gaugeTensor (u : ContinuousGauge E) : CovariantSobolev.Tensor (n := 4) (V := EndFiber E) 0 :=
  fun q => ContinuousMultilinearMap.constOfIsEmpty ℝ _
    (show EndFiber E q from (u.map q).toContinuousLinearMap)

/-- Smooth equivariant extension of the actual lifted full SU(2) automorphism,
using the original negative-phase deck character, including the axis. -/
def OrbifoldSmoothGaugeInChart {ν : ℕ} {omega : ℝ}
    (C : ASDAdjoint.OrbifoldChart E ν omega) (u : ASDConfiguration.SmoothGauge E) : Prop :=
  ∃ f : Model 4 → ASDAdjoint.EndModel,
    ContDiffOn ℝ ∞ f (ASDGeometry.uniformizingSource G ν C.chart) ∧
    (∀ (z : ASDAdjoint.OffAxisSource (G := G) ν C.chart) (v : SU2Model),
      f z.val v = C.unitaryFrame z
        (u.map (ASDAdjoint.coverPoint ν C.chart z) ((C.unitaryFrame z).symm v))) ∧
    (∀ z ∈ ASDGeometry.uniformizingSource G ν C.chart, ∀ v w : SU2Model,
      inner ℂ (f z v) (f z w) = inner ℂ v w ∧
      (f z v) 0 * (f z w) 1 - (f z v) 1 * (f z w) 0 =
        v 0 * w 1 - v 1 * w 0) ∧
    (∀ (k : ℤ) (z : Model 4), z ∈ ASDGeometry.uniformizingSource G ν C.chart →
      ∀ v : SU2Model, f (ASDAdjoint.deckCoordinates ν k z) v =
        ASDAdjoint.deckUnitaryAction ν C.ell k
          (f z (ASDAdjoint.deckUnitaryAction ν C.ell (-k) v)))

def OrbifoldSmoothGauge {ν : ℕ} {omega : ℝ}
    (atlas : ASDAdjoint.OrbifoldAtlas E ν omega) (u : ASDConfiguration.SmoothGauge E) : Prop :=
  ∀ s : Completion.Surface d, OrbifoldSmoothGaugeInChart E (atlas.charts s) u

abbrev endCoefficientDimension := Module.finrank ℝ EndModel
def endCoefficientBasis := Module.finBasis ℝ EndModel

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
       CovariantSobolev.SmoothTensor EndModel
         (gaugeTensor E (ContinuousGauge.ofSmooth E u)) ∧
       ∀ j : Fin m, MemLp
         (CovariantSobolev.weightedJet EndModel g DE.val endCoefficientBasis (fun _ => 1)
           (gaugeTensor E (ContinuousGauge.ofSmooth E u)) (j.val + 1)) 2 μ}
abbrev PositiveJetSpace : Type _ := by
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    PiLp 2 (fun j : Fin m =>
      Lp (CovariantSobolev.JetValue (n := 4) (r := endCoefficientDimension) 0 (j.val + 1)) 2 μ)
def positiveJetMap (u : SmoothCore E H atlas g μ Aref DE m) : PositiveJetSpace μ m := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
  exact
    WithLp.toLp 2 fun j => (u.property.2.2 j).toLp
       (CovariantSobolev.weightedJet EndModel g DE.val endCoefficientBasis (fun _ => 1)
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
abbrev WeakJets := CovariantWeakSobolev.WeakJetFamily (n := 4) (V := EndFiber E) 0 m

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
     (∀ j : Fin m, CovariantWeakSobolev.WeakCovariantDerivative EndModel g DE.val
       endCoefficientBasis (T j.castSucc) (T j.succ)) ∧
     ∀ j : Fin m,
       (CovariantWeakSobolev.weightedTensor EndModel g endCoefficientBasis (fun _ => 1)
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
    (a b : ASDClosedGraph.Configuration E J atlas g μ Asu DA m) : Prop := by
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
       ASDDomains.PhysicalRealization E J atlas g μ Asu.val.val DA 1 (m - 1) phi a aa ∧
       ASDDomains.PhysicalRealization E J atlas g μ Asu.val.val DA 1 (m - 1) phi b bb ∧
       WeakJetRealization E H g μ Asu.val.val DEsu m u.val.1 u.val.2 T ∧
       0 < m ∧ ∀ (hm : 0 < m), ∀ᵐ q ∂μ,
         ∀ (v : TangentSpace (𝓡 4) q) (s : E.Fiber q),
           ASDAdjoint.FrobeniusEnd.toEnd _ (T ⟨1,by omega⟩ q (fun _ => v)) s +
             ASDAdjoint.AdjointFiber.toEnd _ (bb q (fun _ => v)) (u.val.1.map q s) =
           u.val.1.map q (ASDAdjoint.AdjointFiber.toEnd _ (aa q (fun _ => v)) s)
def Equivalent (a b : ASDClosedGraph.Configuration E J atlas g μ Asu DA m) : Prop :=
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
    (a : ASDClosedGraph.Configuration E J atlas g μ Asu DA m),
    ∃! b : ASDClosedGraph.Configuration E J atlas g μ Asu DA m,
      Intertwines E H atlas g μ m J Asu DA DEsu (fun _ => 1) u a b

/-- Gauge invariance of the concrete closed-graph ASD equation is not assumed. -/
def ASDInvariantGoal : Prop :=
  ∀ (a b : ASDClosedGraph.Configuration E J atlas g μ Asu DA m),
    Equivalent E H atlas g μ m J Asu DA DEsu phi a b →
      (ASDClosedGraph.IsSolution E J atlas g μ Asu DA m phi a ↔
        ASDClosedGraph.IsSolution E J atlas g μ Asu DA m phi b)

/-- Same explicit relation, restricted to actual solutions; no closure of orbits. -/
abbrev ModuliCoequalizer :=
  Quot (fun a b : ASDClosedGraph.Solution E J atlas g μ Asu DA m phi =>
    Equivalent E H atlas g μ m J Asu DA DEsu phi a.val b.val)


/-- These aliases pin the ORIGINAL nonlinear domain/equation to phi=1.
The exponential end rescaling is reserved for the deformation index domain. -/
abbrev OriginalConfiguration := ASDClosedGraph.Configuration E J atlas g μ Asu DA m
abbrev OriginalSolution := ASDClosedGraph.Solution E J atlas g μ Asu DA m (fun _ => 1)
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
    ASDDomains.PhysicalRealization E J atlas g μ Asu.val.val DA 1 (m - 1)
      (fun _ => 1) u a →
    A.val.val = ASDAdjoint.addToConnection E Asu.val.val a →
      (Reducible E H atlas g μ m J Asu DA DEsu u ↔ ASDConfiguration.IsReducible E A)

end KnotHolonomy.FullContracts20261013.ASDWeightedGauge



