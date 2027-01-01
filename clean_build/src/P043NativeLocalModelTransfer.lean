import P043NativeLocalTensorDescent

/-! Transport one actual smooth local tensor model to any unchanged
native chart. The carrier is the true partial overlap and every tensor
slot uses its actual derivative. -/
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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalModelTransfer
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open P037NativeAtlas NativeInvariantSmoothing
open KnotHolonomy.P036LocalSmoothDescent
universe uM uE uH uV
variable {M : Type uM} [TopologicalSpace M] [T2Space M]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type uH} [TopologicalSpace H] [ChartedSpace H M]
  {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (I : ModelWithCorners ℝ E H) {m q : ℕ}
  (D F : PartialDiffeomorph I 𝓘(ℝ,NativeE m) M (NativeE m) ∞)
  (T : M→ContinuousMultilinearMap ℝ (fun _ : Fin q=>E) V) (O : Set M)

def reading (z : NativeE m) : NativeOrdered m q V :=
  (T (D.symm z)).compContinuousLinearMap (fun _=>mfderiv 𝓘(ℝ,NativeE m) I D.symm z)

local notation "e" => D.symm.trans F

theorem inverse_value (z : NativeE m) (hz : z∈(e).source) :
    F.symm (e z)=D.symm z := F.left_inv hz.2

theorem inverse_derivative (z : NativeE m) (hz : z∈(e).source) :
    (mfderiv 𝓘(ℝ,NativeE m) I F.symm (e z)).comp (fderiv ℝ e z)=
      mfderiv 𝓘(ℝ,NativeE m) I D.symm z := by
  have he : F.symm ∘ e =ᶠ[𝓝 z] D.symm := by
    filter_upwards [(e).open_source.mem_nhds hz] with y hy
    exact inverse_value I D F y hy
  have hd : mfderiv 𝓘(ℝ,NativeE m) I (F.symm ∘ e) z=
      mfderiv 𝓘(ℝ,NativeE m) I D.symm z := he.mfderiv_eq
  rw [mfderiv_comp z (F.symm.mdifferentiableAt (by simp) (F.map_source hz.2))
    ((e).mdifferentiableAt (by simp) hz),mfderiv_eq_fderiv] at hd
  exact hd

variable (U : Set (NativeE m)) (hU : IsOpen U) (hUF : U⊆F.target)
  (A : NativeE m→NativeOrdered m q V) (hA : ContDiffOn ℝ ∞ A U)
  (hread : ∀z∈U,F.symm z∈O→A z=reading I F T z)

def carrier : Set (NativeE m) := (e).source∩e⁻¹' U

include hU in
theorem carrier_open : IsOpen (carrier I D F U) :=
  (e).toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage (e).open_source hU

def value (z : NativeE m) : NativeOrdered m q V :=
  (A (e z)).compContinuousLinearMap (fun _=>fderiv ℝ e z)

include hA in
theorem value_smooth : ContDiffOn ℝ ∞ (value I D F A) (carrier I D F U) := by
  have he : ContDiffOn ℝ ∞ e (e).source := (e).contMDiffOn_toFun.contDiffOn
  have hc : ContDiffOn ℝ ∞ (A ∘ e) (carrier I D F U) :=
    hA.comp (he.mono inter_subset_left) (fun _ h=>h.2)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ e) (carrier I D F U) := by
    intro z hz
    exact ((he.contDiffAt ((e).open_source.mem_nhds hz.1)).fderiv_right (by simp)).contDiffWithinAt
  exact orderedPullback_smooth m q V _ (A ∘ e) (fderiv ℝ e) hc hd

include hread in
theorem value_read (z : NativeE m) (hz : z∈carrier I D F U) (hp : D.symm z∈O) :
    value I D F A z=reading I D T z := by
  have hfp : F.symm (e z)∈O := (inverse_value I D F z hz.1).symm ▸ hp
  unfold value
  rw [hread (e z) hz.2 hfp]
  apply ContinuousMultilinearMap.ext
  intro v
  change T (F.symm (e z))
    (fun a=>mfderiv 𝓘(ℝ,NativeE m) I F.symm (e z) (fderiv ℝ e z (v a)))=
    T (D.symm z) (fun a=>mfderiv 𝓘(ℝ,NativeE m) I D.symm z (v a))
  let v' : Fin q→E := fun a=>
    (mfderiv 𝓘(ℝ,NativeE m) I F.symm (e z) : NativeE m→L[ℝ]E)
      (fderiv ℝ e z (v a))
  have hv : v'=(fun a=>(mfderiv 𝓘(ℝ,NativeE m) I D.symm z : NativeE m→L[ℝ]E) (v a)) := by
    funext a
    exact congrArg (fun G : NativeE m→L[ℝ]E=>G (v a)) (inverse_derivative I D F z hz.1)
  exact (congrArg (fun p : M=>T p v') (inverse_value I D F z hz.1)).trans
    (congrArg (T (D.symm z)) hv)

def localData (z : NativeE m) (hz : z∈D.target) (hF : D.symm z∈F.source)
    (hcenter : F (D.symm z)∈U) :
    LocalSmoothData D.target (D.target∩D.symm⁻¹' O) (reading I D T) z where
  carrier := carrier I D F U
  open_carrier := carrier_open I D F U hU
  mem_carrier := ⟨⟨hz,hF⟩,hcenter⟩
  domain := fun _ h=>h.1.1
  value := value I D F A
  smooth := value_smooth I D F U A hA
  agrees := by
    intro y hy
    exact value_read I D F T O U A hread y hy.1 hy.2.2

#print axioms localData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043NativeLocalModelTransfer
