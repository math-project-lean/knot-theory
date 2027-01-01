import P043RotationNativeSmooth
import P036LocalSmoothDescent

/-! Smooth local representatives of an actual intrinsic tensor descend
to the entire old manifold cover. All overlap derivatives are the true
old partial-diffeomorphism derivatives. No global extension is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorDescent
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open P037NativeAtlas NativeInvariantSmoothing
open KnotHolonomy.P036LocalSmoothDescent
universe uM uE uH uV uI
variable {M : Type uM} [TopologicalSpace M] [T2Space M]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] [ChartedSpace H M]
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (I : ModelWithCorners ℝ E H) {m q : ℕ} {ι : Type uM}
  (C : ι → PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (T : M → ContinuousMultilinearMap ℝ (fun _ : Fin q => E) V) (O : Set M)

def raw (i : ι) (z : NativeE m) : NativeOrdered m q V :=
  (T ((C i).symm z)).compContinuousLinearMap
    (fun _ => mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z)

def regularSet (i : ι) : Set (NativeE m) :=
  (C i).target ∩ (C i).symm⁻¹' O

theorem inverse_overlap (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) :
    (C j).symm (overlap I C i j z)=(C i).symm z :=
  (C j).left_inv hz.2

theorem inverse_overlap_derivative (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) :
    (mfderiv 𝓘(ℝ,NativeE m) I (C j).symm (overlap I C i j z)).comp
      (fderiv ℝ (overlap I C i j) z)=mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z := by
  have he : ((C j).symm ∘ overlap I C i j) =ᶠ[𝓝 z] (C i).symm := by
    filter_upwards [(overlap I C i j).open_source.mem_nhds hz] with y hy
    exact inverse_overlap I C i j y hy
  have hd : mfderiv 𝓘(ℝ,NativeE m) I ((C j).symm ∘ overlap I C i j) z=
      mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z := he.mfderiv_eq
  rw [mfderiv_comp z ((C j).symm.mdifferentiableAt (by simp) ((C j).map_source hz.2))
      ((overlap I C i j).mdifferentiableAt (by simp) hz),mfderiv_eq_fderiv] at hd
  exact hd

abbrev LocalData := ∀ (i : ι) (z : NativeE m), z∈(C i).target →
  Nonempty (LocalSmoothData (C i).target (regularSet I C O i) (raw I C T i) z)

variable (L : LocalData I C T O)

def family (i : ι) : NativeE m → NativeOrdered m q V :=
  extension (C i).target (regularSet I C O i) (raw I C T i) (L i)

variable (dense : ∀ (i : ι) (U : Set (NativeE m)), IsOpen U → U⊆(C i).target →
  U⊆closure (U∩regularSet I C O i))
include dense

theorem family_smooth (i : ι) : ContDiffOn ℝ ∞ (family I C T O L i) (C i).target :=
  extension_contDiffOn _ _ _ _ (dense i)

theorem family_read (i : ι) (z : NativeE m) (hz : z∈regularSet I C O i) :
    family I C T O L i z=raw I C T i z :=
  extension_agrees _ _ _ _ (dense i) (fun _ h => h.1) hz

theorem family_local (i : ι) (z : NativeE m) (hz : z∈(C i).target)
    (l : LocalSmoothData (C i).target (regularSet I C O i) (raw I C T i) z) :
    EqOn (family I C T O L i) l.value l.carrier :=
  extension_eq_local _ _ _ _ (dense i) hz l

omit dense in
theorem raw_covariant (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) (v : Fin q → NativeE m) :
    raw I C T j (overlap I C i j z)
      (fun a => fderiv ℝ (overlap I C i j) z (v a))=raw I C T i z v := by
  change T ((C j).symm (overlap I C i j z))
    (fun a => mfderiv 𝓘(ℝ,NativeE m) I (C j).symm (overlap I C i j z)
      (fderiv ℝ (overlap I C i j) z (v a)))=
    T ((C i).symm z) (fun a => mfderiv 𝓘(ℝ,NativeE m) I (C i).symm z (v a))
  rw [inverse_overlap I C i j z hz]
  congr 1
  funext a
  exact congrArg (fun D => D (v a))
    (inverse_overlap_derivative I C i j z hz)

theorem family_covariant (i j : ι) (z : NativeE m)
    (hz : z∈(overlap I C i j).source) (v : Fin q → NativeE m) :
    family I C T O L j (overlap I C i j z)
      (fun a => fderiv ℝ (overlap I C i j) z (v a))=family I C T O L i z v := by
  let e := overlap I C i j
  have he : ContDiffOn ℝ ∞ e e.source := e.contMDiffOn_toFun.contDiffOn
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) e.source := by
    intro y hy
    exact ((he.contDiffAt (e.open_source.mem_nhds hy)).fderiv_right (by simp)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ (family I C T O L j ∘ e) e.source :=
    (family_smooth I C T O L dense j).comp he
      (fun y hy => (C j).map_source hy.2)
  have hp := orderedPullback_smooth m q V e.source
    (family I C T O L j ∘ e) (fderiv ℝ e) hf hd
  have heq : EqOn
      (fun y => (family I C T O L j (e y)).compContinuousLinearMap (fun _ => fderiv ℝ e y))
      (family I C T O L i) (e.source∩regularSet I C O i) := by
    intro y hy
    have hj : e y∈regularSet I C O j := by
      refine ⟨(C j).map_source hy.1.2,?_⟩
      change (C j).symm (e y)∈O
      rw [inverse_overlap I C i j y hy.1]
      exact hy.2.2
    change (family I C T O L j (e y)).compContinuousLinearMap (fun _=>fderiv ℝ e y)=
      family I C T O L i y
    erw [family_read I C T O L dense j (e y) hj,
      family_read I C T O L dense i y hy.2]
    apply ContinuousMultilinearMap.ext
    intro w
    exact raw_covariant I C T i j y hy.1 w
  have hall := heq.of_subset_closure hp.continuousOn
    ((family_smooth I C T O L dense i).continuousOn.mono (fun _ h => h.1))
    inter_subset_left (dense i e.source e.open_source (fun _ h => h.1))
  exact congrArg (fun A : NativeOrdered m q V => A v) (hall hz)

theorem family_support (K : Set M) (hK : IsCompact K)
    (hzero : ∀ p∈O,p∉K → T p=0) (i : ι) (z : NativeE m)
    (hz : z∈(C i).target) (hp : (C i).symm z∉K) : family I C T O L i z=0 := by
  let U := (C i).target ∩ (C i).symm⁻¹' Kᶜ
  have hU : IsOpen U :=
    (C i).symm.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage
      (C i).open_target hK.isClosed.isOpen_compl
  let l : LocalSmoothData (C i).target (regularSet I C O i) (raw I C T i) z := {
    carrier := U
    open_carrier := hU
    mem_carrier := ⟨hz,hp⟩
    domain := inter_subset_left
    value := fun _ => 0
    smooth := contDiffOn_const
    agrees := by
      intro y hy
      have ht := hzero ((C i).symm y) hy.2.2 hy.1.2
      apply ContinuousMultilinearMap.ext
      intro w
      change 0=T ((C i).symm y) (fun a => mfderiv 𝓘(ℝ,NativeE m) I (C i).symm y (w a))
      rw [ht]
      rfl }
  exact family_local I C T O L dense i z hz l l.mem_carrier

omit dense in
theorem family_off (i : ι) (z : NativeE m) (hz : z∉(C i).target) :
    family I C T O L i z=0 := by
  simp only [family,extension,dif_neg hz]

#print axioms raw_covariant
#print axioms family_covariant
#print axioms family_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalTensorDescent
