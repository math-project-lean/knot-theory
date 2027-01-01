import P043GlobalSelectedCoefficientReadback
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.I02Quotient

/-! Exact generic pairing identities, separated for accepted object/type readback.
Every statement retains the original native definitions and selected providers. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function
open scoped Topology ContDiff BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedPairingReadback
open Geometry.GG02.NormalizedFamily809 GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open NativeFiniteJets
universe u v

/-! This is the unchanged ordered self-pairing formula before substituting
large original atlas and selected-fibre dictionaries. -/
abbrev orderedSelfPairingLiteral {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (m q : ℕ) (G : NativeE m→L[ℝ]NativeE m→L[ℝ]ℝ)
    (T : NativeOrdered m q V) : ℝ :=
  ∑ b : Fin q→Fin m, ∑ c : Fin q→Fin m,
    (∏ l : Fin q,
      ((KnotHolonomy.ContractRevision20261109.SourcePositiveMetricGram.metricGram
        (EuclideanSpace.basisFun (Fin m) ℝ).toBasis G)⁻¹) (b l) (c l)) *
    inner ℝ (T (fun l=>EuclideanSpace.basisFun (Fin m) ℝ (b l)))
      (T (fun l=>EuclideanSpace.basisFun (Fin m) ℝ (c l)))

/-! The original native pairing is this literal formula with the same
point fibre and its actual dictionaries. This identity is checked before
substituting either physical atlas. -/
set_option backward.isDefEq.respectTransparency true in
theorem nativeOrderedSelfPairingLiteral {M : Type u} [TopologicalSpace M]
    (A : NativeAtlasData M) (V : A.Chart → Type v)
    [hN : ∀ i, NormedAddCommGroup (V i)] [hI : ∀ i, InnerProductSpace ℝ (V i)]
    (q : ℕ) (g : NativeMetricData A) (i : A.Chart) (z : A.Model)
    (T : NativeOrdered A.dimension q (V i)) :
    @nativeOrderedPairing M _ A V hN hI q g i z T T =
      @orderedSelfPairingLiteral (V i) (hN i) (hI i) A.dimension q
        (g.tensor i z) T := by
  rfl


/-! The finite jet sum is congruent whenever every original ordered
self-pairing agrees.  Perform this sum conversion before substituting any
physical atlas, metric, connection, or compact core. -/
set_option backward.isDefEq.respectTransparency true in
theorem nativeJetSelfPairing_congr {M : Type u} [TopologicalSpace M]
    (A A' : NativeAtlasData M) (V : A.Chart→Type v) (V' : A'.Chart→Type v)
    [hN : ∀i, NormedAddCommGroup (V i)] [hI : ∀i, InnerProductSpace ℝ (V i)]
    [hN' : ∀i, NormedAddCommGroup (V' i)] [hI' : ∀i, InnerProductSpace ℝ (V' i)]
    (B : NativeAdjointData A V) (B' : NativeAdjointData A' V') (q : ℕ)
    (R : NativeOrderedTensorData A V B q)
    (R' : NativeOrderedTensorData A' V' B' q)
    (C : LocalConnectionCoefficients A V) (C' : LocalConnectionCoefficients A' V')
    (g : NativeMetricData A) (g' : NativeMetricData A')
    (s : NativeCompactCore.Core A (fun i=>NativeOrdered A.dimension q (V i))
      R.toNativeLinearTransport)
    (t : NativeCompactCore.Core A' (fun i=>NativeOrdered A'.dimension q (V' i))
      R'.toNativeLinearTransport)
    (a : ℕ) (i : A.Chart) (i' : A'.Chart) (z : A.Model) (z' : A'.Model)
    (h : ∀ k, nativeOrderedPairing g i z
      (orderedCovariantTensorJet C s k i z) (orderedCovariantTensorJet C s k i z) =
      nativeOrderedPairing g' i' z'
      (orderedCovariantTensorJet C' t k i' z') (orderedCovariantTensorJet C' t k i' z')) :
    nativeJetPairing C g s s a i z = nativeJetPairing C' g' t t a i' z' := by
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro k hk
  exact h k


/-! A finite selection uses precisely the original point fibre, norm, and
inner product of its normalized index.  Prove this conversion while the
finite atlases are still independent variables. -/
section SelectedPairing
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (anchor : Circle) (hn : 0<n)
local instance selectedPairingTopology :
    TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

/-! A GG07 native atlas has the actual four-dimensional model.  Check the
native-to-literal4 endpoint while its finite presentation is a variable. -/
set_option backward.isDefEq.respectTransparency true in
theorem selectedNativeOrderedSelfPairingLiteral (A : GG07Data x d n S hn)
    (q : ℕ) (g : NativeMetricData A.native) (i : A.native.Chart) (z : E4)
    (T : NativeOrdered 4 q (selectedFibre x d n S hS hAb anchor hn A i)) :
    @nativeOrderedPairing (ActualTwoCapAttachment x d S.completion)
      (Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion)
      A.native (selectedFibre x d n S hS hAb anchor hn A)
      (selectedFibreNormed x d n S hS hAb anchor hn A)
      (selectedFibreInner x d n S hS hAb anchor hn A) q g i z T T =
    @orderedSelfPairingLiteral (selectedFibre x d n S hS hAb anchor hn A i)
      (selectedFibreNormed x d n S hS hAb anchor hn A i)
      (selectedFibreInner x d n S hS hAb anchor hn A i) 4 q (g.tensor i z) T := by
  exact @nativeOrderedSelfPairingLiteral
    (ActualTwoCapAttachment x d S.completion)
    (Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion)
    A.native (selectedFibre x d n S hS hAb anchor hn A)
    (selectedFibreNormed x d n S hS hAb anchor hn A)
    (selectedFibreInner x d n S hS hAb anchor hn A) q g i z T


set_option backward.isDefEq.respectTransparency true in
theorem normalizedSelfPairingLiteral_congr
    (i j : Normalized809Index x d n S) (hi : i=j) (q : ℕ)
    (G H : E4→L[ℝ]E4→L[ℝ]ℝ)
    (T : NativeOrdered 4 q (originalChartFibre x d n S hS hAb anchor i))
    (U : NativeOrdered 4 q (originalChartFibre x d n S hS hAb anchor j))
    (hG : G=H) (hT : HEq T U) :
    @orderedSelfPairingLiteral (originalChartFibre x d n S hS hAb anchor i)
      (originalChartNormed x d n S hS hAb anchor i)
      (originalChartInner x d n S hS hAb anchor i) 4 q G T =
    @orderedSelfPairingLiteral (originalChartFibre x d n S hS hAb anchor j)
      (originalChartNormed x d n S hS hAb anchor j)
      (originalChartInner x d n S hS hAb anchor j) 4 q H U := by
  cases hi
  cases hG
  cases hT
  rfl


set_option backward.isDefEq.respectTransparency true in
theorem selectedSelfPairingLiteral_congr (A B : GG07Data x d n S hn)
    (i : A.native.Chart) (j : B.native.Chart)
    (hi : A.charts.finite.index i=B.charts.finite.index j) (q : ℕ)
    (G H : E4→L[ℝ]E4→L[ℝ]ℝ)
    (T : NativeOrdered 4 q (selectedFibre x d n S hS hAb anchor hn A i))
    (U : NativeOrdered 4 q (selectedFibre x d n S hS hAb anchor hn B j))
    (hG : G=H) (hT : HEq T U) :
    @orderedSelfPairingLiteral (selectedFibre x d n S hS hAb anchor hn A i)
      (selectedFibreNormed x d n S hS hAb anchor hn A i)
      (selectedFibreInner x d n S hS hAb anchor hn A i) 4 q G T =
    @orderedSelfPairingLiteral (selectedFibre x d n S hS hAb anchor hn B j)
      (selectedFibreNormed x d n S hS hAb anchor hn B j)
      (selectedFibreInner x d n S hS hAb anchor hn B j) 4 q H U := by
  change
    @orderedSelfPairingLiteral
      (originalChartFibre x d n S hS hAb anchor (A.charts.finite.index i))
      (originalChartNormed x d n S hS hAb anchor (A.charts.finite.index i))
      (originalChartInner x d n S hS hAb anchor (A.charts.finite.index i)) 4 q G T =
    @orderedSelfPairingLiteral
      (originalChartFibre x d n S hS hAb anchor (B.charts.finite.index j))
      (originalChartNormed x d n S hS hAb anchor (B.charts.finite.index j))
      (originalChartInner x d n S hS hAb anchor (B.charts.finite.index j)) 4 q H U
  exact normalizedSelfPairingLiteral_congr x d n S hS hAb anchor
    (A.charts.finite.index i) (B.charts.finite.index j) hi q G H T U hG hT

end SelectedPairing

#print axioms nativeOrderedSelfPairingLiteral
#print axioms nativeJetSelfPairing_congr
#print axioms selectedNativeOrderedSelfPairingLiteral
#print axioms selectedSelfPairingLiteral_congr
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalSelectedPairingReadback
