import P053RefinedLC
import P053SignedGlobalJets

/-! Every ordered covariant slot and finite-jet pairing respects the
actual sign refinement. The only initial readback is the literal tensor
pullback, later supplied by the original compact-core refinement. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold BigOperators InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedJets
open P037NativeAtlas P037OrientedCharts P037OrientedGeometry
open NativeFiniteJets P026TensorAllSlots
universe u v w r
variable {M ι : Type u} [TopologicalSpace M] [T2Space M]
  {EM : Type v} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type w} [TopologicalSpace HM] [ChartedSpace HM M]
  (I : ModelWithCorners ℝ EM HM) {m : ℕ} [NeZero m]
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (cover : ∀ p : M, ∃ i, p ∈ (C i).source)
  (cal : CalibrationData I C)
local notation "Raw" => ofDiffeomorphicCover I C cover
local notation "Plus" => P037OrientedGeometry.atlas I C cal cover
variable (g : NativeMetricData (ofDiffeomorphicCover I C cover))
include g
local notation "G" => P037OrientedGeometry.metric I C cal cover g
variable (V : Type r) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "RawC" => P053.SignedGlobalJets.connection Raw g V
local notation "PlusC" => P053.SignedGlobalJets.connection Plus G V
variable (a : ι × Bool)
local notation "K" => (signEquiv (m:=m) a.2).symm

theorem covariant_two {q : ℕ} (s t : NativeE m → NativeOrdered m q V)
    (hs : ContDiffOn ℝ ∞ s ((Plus).domain a))
    (ht : ContDiffOn ℝ ∞ t ((Raw).domain a.1))
    (hread : ∀ y ∈ (Plus).domain a, ∀ v : Fin q → NativeE m,
      t (K y) (fun j => K (v j)) = s y v)
    (z : NativeE m) (hz : z ∈ (Plus).domain a) (v : Fin (q+1) → NativeE m) :
    orderedCovariantTensor RawC a.1 t (K z) (fun j => K (v j)) =
      orderedCovariantTensor PlusC a s z v := by
  have hd (y : NativeE m) : fderiv ℝ (K) y = (K).toContinuousLinearMap :=
    (K).hasFDerivAt.fderiv
  have hdK : DifferentiableAt ℝ (fun y : NativeE m => fderiv ℝ (K) y) z := by
    simpa only [hd] using
      (differentiableAt_const ((K).toContinuousLinearMap) :
        DifferentiableAt ℝ (fun _ : NativeE m => (K).toContinuousLinearMap) z)
  have h := direction_natural (P026LC.nativeLC Plus G a) (P026LC.nativeLC Raw g a.1)
    (fun _ => (0 : NativeE m →L[ℝ] V →L[ℝ] V))
    (fun _ => (0 : NativeE m →L[ℝ] V →L[ℝ] V))
    K (fun _ => ContinuousLinearMap.id ℝ V) s t z (v 0) (Fin.tail v)
    (K).differentiableAt
    hdK
    (differentiableAt_const _)
    ((hs.contDiffAt (((Plus).domain_open a).mem_nhds hz)).differentiableAt (by simp))
    ((ht.contDiffAt (((Raw).domain_open a.1).mem_nhds
      (P037OrientedMetric.refined_target_raw I C cal.sign cal.locally_constant a z hz))).differentiableAt (by simp))
    (by
      filter_upwards [((Plus).domain_open a).mem_nhds hz] with y hy
      intro b
      simp only [hd,ContinuousLinearMap.id_apply]
      change t (K y) (fun j => K (b j)) = s y b
      exact hread y hy b)
    (by intro b; simp)
    (P053RefinedLC.nativeLC_change I C cover cal g a z hz (v 0))
  rw [P053.SignedGlobalJets.covariant_is_operator,P053.SignedGlobalJets.covariant_is_operator]
  simp +unfoldPartialApp only [P026NativeTensorOperator.operator,derivative,
    ContinuousLinearMap.uncurryLeft_apply,hd,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearMap.id_apply,Fin.tail] at h ⊢
  convert h using 1 <;> rfl

variable (BRaw : NativeAdjointData (ofDiffeomorphicCover I C cover) (fun _ => V))
  (BPlus : NativeAdjointData (P037OrientedGeometry.atlas I C cal cover) (fun _ => V)) {q : ℕ}
  (RRaw : NativeOrderedTensorData (ofDiffeomorphicCover I C cover) (fun _ => V) BRaw q)
  (RPlus : NativeOrderedTensorData (P037OrientedGeometry.atlas I C cal cover) (fun _ => V) BPlus q)
local notation "RawCore" => NativeCompactCore.Core Raw (fun _ => NativeOrdered m q V) RRaw.toNativeLinearTransport
local notation "PlusCore" => NativeCompactCore.Core Plus (fun _ => NativeOrdered m q V) RPlus.toNativeLinearTransport

theorem jets (s : RawCore) (t : PlusCore)
    (hread : ∀ y ∈ (Plus).domain a, ∀ v : Fin q → NativeE m,
      s.val a.1 (K y) (fun j => K (v j)) = t.val a y v) :
    ∀ k z, z ∈ (Plus).domain a → ∀ v : Fin (q+k) → NativeE m,
      orderedCovariantTensorJet RawC s k a.1 (K z) (fun j => K (v j)) =
        orderedCovariantTensorJet PlusC t k a z v := by
  intro k
  induction k with
  | zero => exact hread
  | succ k ih =>
      intro z hz v
      exact covariant_two I C cover cal g V a
        (orderedCovariantTensorJet PlusC t k a) (orderedCovariantTensorJet RawC s k a.1)
        (orderedCovariantTensorJet_smooth PlusC t
          (P053.SignedGlobalJets.connection_smooth Plus G V)
          (P053.SignedGlobalJets.christoffel_smooth Plus G V) k a)
        (orderedCovariantTensorJet_smooth RawC s
          (P053.SignedGlobalJets.connection_smooth Raw g V)
          (P053.SignedGlobalJets.christoffel_smooth Raw g V) k a.1) ih z hz v

theorem pairing (s u : RawCore) (t v : PlusCore)
    (hs : ∀ y ∈ (Plus).domain a, ∀ b : Fin q → NativeE m,
      s.val a.1 (K y) (fun j => K (b j)) = t.val a y b)
    (hu : ∀ y ∈ (Plus).domain a, ∀ b : Fin q → NativeE m,
      u.val a.1 (K y) (fun j => K (b j)) = v.val a y b)
    (order : ℕ) (z : NativeE m) (hz : z ∈ (Plus).domain a) :
    nativeJetPairing RawC g s u order a.1 (K z) = nativeJetPairing PlusC G t v order a z := by
  let e := Geometry.GG37.nativeMetricFrame Plus G a z
  let f := fun j => K (e j)
  have he := Geometry.GG37.nativeMetricFrame_orthonormal Plus G a z hz
  have hf (j k : Fin m) : (g).tensor a.1 (K z) (f j) (f k) = if j=k then 1 else 0 := by
    change (G).tensor a z (e j) (e k) = _
    exact he j k
  unfold nativeJetPairing
  apply Finset.sum_congr rfl
  intro k _
  rw [← pairing_in_any_actual_orthonormalFrame g a.1 (K z) f hf,
    ← pairing_in_any_actual_orthonormalFrame G a z e he]
  apply Finset.sum_congr rfl
  intro b _
  change inner ℝ
    (orderedCovariantTensorJet RawC s k a.1 (K z) (fun j => K (e (b j))))
    (orderedCovariantTensorJet RawC u k a.1 (K z) (fun j => K (e (b j)))) = _
  rw [jets I C cover cal g V a BRaw BPlus RRaw RPlus s t hs k z hz,
    jets I C cover cal g V a BRaw BPlus RRaw RPlus u v hu k z hz]

#print axioms covariant_two
#print axioms jets
#print axioms pairing
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P053RefinedJets
end
