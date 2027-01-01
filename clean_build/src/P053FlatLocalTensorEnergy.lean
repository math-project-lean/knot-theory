import P053LocalTensorJetEnergy
import P053FlatNativePacket

/-! The original flat native packet constructor supplies the compact
extension required by the local energy theorem. Only geometric chart,
connection and metric data occur here; no norm estimate is an input. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000
set_option maxRecDepth 4096
open Set Function Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatLocalTensorEnergy
open P037NativeAtlas P037OriginalFlat P053FlatNativePacket NativeFiniteJets
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {EM : Type w} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type r} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {dim : ℕ}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE dim) M (NativeE dim) ∞)
  (covers : ∀ p : M, ∃ i, p ∈ (C i).source)
local notation "A" => ofDiffeomorphicCover I C covers
local notation "F" => InitialFibre x d S hS hAb anchor
local notation "Adj" => nativeCoefficients x d S hS hAb anchor A
variable (AL : NativeAtlasLaws (ofDiffeomorphicCover I C covers))
  (Conn : LocalConnectionCoefficients (ofDiffeomorphicCover I C covers)
    (fun _ => InitialFibre x d S hS hAb anchor))
  (hConn : ∀ i, ContDiffOn ℝ ∞ (Conn.coefficient i) ((ofDiffeomorphicCover I C covers).domain i))
  (hΓ : ∀ i, ContDiffOn ℝ ∞ (Conn.christoffel i) ((ofDiffeomorphicCover I C covers).domain i))
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (i : (ofDiffeomorphicCover I C covers).Chart) (q m rank : ℕ)
  (Q : Set (NativeE dim)) (hQ : IsCompact Q)
  (hQU : Q ⊆ (ofDiffeomorphicCover I C covers).domain i)
  (L : NativeOrdered dim q (InitialFibre x d S hS hAb anchor) ≃L[ℝ] NativeE rank)

include hConn hΓ hQ hQU AL in
theorem compact_open_two_sided :
    ∃ Fwd Rev : ℝ, 0 < Fwd ∧ 0 < Rev ∧
      ∀ (U : Set (NativeE dim)), IsOpen U → U ⊆ (A).domain i → Q ⊆ U →
        ∀ f : NativeE dim → NativeOrdered dim q F,
          ContDiffOn ℝ ∞ f U → ∀ z ∈ Q,
            P038.FlatJetEnergy.energy dim rank m (L ∘ f) z ≤
              Fwd * _root_.P053.CrossAtlasTensorNaturality.finitePairing
                (Conn.christoffel i) (Conn.coefficient i) f f m z
                (Geometry.GG37.nativeMetricFrame A g i z) ∧
            _root_.P053.CrossAtlasTensorNaturality.finitePairing
                (Conn.christoffel i) (Conn.coefficient i) f f m z
                (Geometry.GG37.nativeMetricFrame A g i z) ≤
              Rev * P038.FlatJetEnergy.energy dim rank m (L ∘ f) z := by
  let Rq := nativeOrdered x d S hS hAb anchor A q
  exact _root_.P053.LocalTensorJetEnergy.compact_open_two_sided A AL Adj Conn hConn hΓ
    g i q m rank Rq Q hQ hQU L
    (GG29Construction.orderedLaws A AL (nativeFibres x d S hS hAb anchor A) Adj
      (nativeCoefficientLaws x d S hS hAb anchor A AL) q)
    rfl
    (fun K hK hKU => orderedSynthesis x d S hS hAb anchor I C covers AL q i K hK hKU)
    (fun K hK hKU p => orderedSynthesis_readback x d S hS hAb anchor I C covers AL q i K hK hKU p)

#print axioms compact_open_two_sided
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053FlatLocalTensorEnergy
