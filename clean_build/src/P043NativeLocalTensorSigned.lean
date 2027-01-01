import P043NativeLocalTensorCore
import P043RotationPartialSigned

/-! Finite signed covariance of the full local extension follows from the
literal covariance on the dense physical region. It is not an extra
property demanded of the constructed output core. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorDescent
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open P037NativeAtlas NativeInvariantSmoothing P039FlatSignedSource
open P043RotationNativeCoordinates
open P037OriginalFlat (globalDeckChange)
universe uM uE uH uV uI
variable {M : Type uM} [TopologicalSpace M] [T2Space M]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] [ChartedSpace H M]
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (I : ModelWithCorners ℝ E H) {m q n : ℕ} [NeZero n] {ι : Type uM}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (T : M → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V) (O : Set M)
  (L : LocalData I C T O)
  (dense : ∀ (i : ι) (U : Set (NativeE m)), IsOpen U → U⊆(C i).target →
    U⊆closure (U∩regularSet I C O i))
  (base : ZMod n → Diffeomorph I I M M ∞)
  (ρ : ZMod n → V →L[ℝ] V)
  (hO : ∀ k,MapsTo (base k) O O)
  (hT : ∀ k p,p∈O → ∀v : Fin q→E,
    T (base k p) (fun a=>mfderiv I I (base k) p (v a))=ρ k (T p v))

include dense hO hT in
theorem family_equivariant (k : ZMod n) (i j : ι) (z : NativeE m)
    (hz : z∈(globalDeckChange I C base k i j).source) (v : Fin q→NativeE m) :
    family I C T O L j (globalDeckChange I C base k i j z)
      (fun a=>fderiv ℝ (globalDeckChange I C base k i j) z (v a))=
      ρ k (family I C T O L i z v) := by
  let G := globalDeckChange I C base k i j
  have hG : ContDiffOn ℝ ∞ G G.source := G.contMDiffOn_toFun.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ G) G.source := by
    intro y hy
    exact ((hG.contDiffAt (G.open_source.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
  have hj : ContDiffOn ℝ ∞ (fun y=>family I C T O L j (G y)) G.source :=
    (family_smooth I C T O L dense j).comp hG (fun y hy=>(C j).map_source hy.2)
  have hl := orderedPullback_smooth m q V G.source
    (fun y=>family I C T O L j (G y)) (fderiv ℝ G) hj hd
  let A : NativeOrdered m q V →L[ℝ] NativeOrdered m q V :=
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin q=>NativeE m) V V (ρ k)
  have hr : ContDiffOn ℝ ∞ (fun y=>(ρ k).compContinuousMultilinearMap
      (family I C T O L i y)) G.source :=
    A.contDiff.comp_contDiffOn ((family_smooth I C T O L dense i).mono (fun _ h=>h.1.1))
  have heq : EqOn
      (fun y=>(family I C T O L j (G y)).compContinuousLinearMap (fun _=>fderiv ℝ G y))
      (fun y=>(ρ k).compContinuousMultilinearMap (family I C T O L i y))
      (G.source∩regularSet I C O i) := by
    intro y hy
    have hp := P043RotationPartialCopy.inverse_deck I C base k i j y hy.1
    have hder := P043RotationPartialCopy.inverse_deck_derivative I C base k i j y hy.1
    have hreg : G y∈regularSet I C O j := by
      refine ⟨(C j).map_source hy.1.2,?_⟩
      change (C j).symm (G y)∈O
      rw [hp]
      exact hO k hy.2.2
    change (family I C T O L j (G y)).compContinuousLinearMap (fun _=>fderiv ℝ G y)=
      (ρ k).compContinuousMultilinearMap (family I C T O L i y)
    erw [family_read I C T O L dense j (G y) hreg,
      family_read I C T O L dense i y hy.2]
    apply ContinuousMultilinearMap.ext
    intro w
    change T ((C j).symm (G y))
      (fun a=>mfderiv 𝓘(ℝ,NativeE m) I (C j).symm (G y) (fderiv ℝ G y (w a)))=
      ρ k (T ((C i).symm y) (fun a=>mfderiv 𝓘(ℝ,NativeE m) I (C i).symm y (w a)))
    have hv : (fun a=>mfderiv 𝓘(ℝ,NativeE m) I (C j).symm (G y) (fderiv ℝ G y (w a)))=
        (fun a=>mfderiv I I (base k) ((C i).symm y)
          (mfderiv 𝓘(ℝ,NativeE m) I (C i).symm y (w a))) := by
      funext a
      exact congrArg (fun D=>D (w a)) hder
    have hpoint := congrArg (fun p : M => T p
      (fun a => (mfderiv 𝓘(ℝ,NativeE m) I (C j).symm (G y) : NativeE m →L[ℝ] E)
        ((fderiv ℝ G y : NativeE m →L[ℝ] NativeE m) (w a)))) hp
    exact hpoint.trans ((congrArg (T (base k ((C i).symm y))) hv).trans
      (hT k ((C i).symm y) hy.2.2 _))
  have hall := heq.of_subset_closure hl.continuousOn hr.continuousOn
    inter_subset_left (dense i G.source G.open_source (fun _ h=>h.1.1))
  exact congrArg (fun F : NativeOrdered m q V=>F v) (hall hz)

#print axioms family_equivariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorDescent
