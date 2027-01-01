import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC08SupportedFilled
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology Filter
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
open SC01
section Generic
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

theorem nativeD_zero_of_local_zero (k : ℕ) (a : NativeSmooth (M:=M) I k) (p : M)
    (ha : ∀ᶠ q in 𝓝 p, a.val q = 0) : (nativeD I k a).val p = 0 := by
  let e := extChartAt I p
  let z := e p
  let f := nativeCoordinate I k a.val p
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hps
  have hs : e.symm z = p := e.left_inv hps
  have hc : ContinuousWithinAt e.symm e.target z := (continuousOn_extChartAt_symm (I := I) (x := p)) z hz
  have ha' : ∀ᶠ q in 𝓝 (e.symm z), a.val q = 0 := hs.symm ▸ ha
  have he : f =ᶠ[𝓝[e.target] z] (fun _ => 0) := by
    filter_upwards [hc.eventually ha'] with u hu
    let L : E →L[ℝ] E :=
      mfderivWithin 𝓘(ℝ,E) I e.symm (range I) u ∘SL
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap
    exact (congrArg (fun W : E [⋀^Fin k]→L[ℝ] ℂ => W.compContinuousLinearMap L) hu).trans (by rfl)
  have h0 : f z = 0 := by
    have hh : a.val p = 0 := ha.self_of_nhds
    have hc := nativeCoordinate_at_center I k a.val p
    change f z = _ at hc
    refine hc.trans ?_
    exact (congrArg (fun W : E [⋀^Fin k]→L[ℝ] ℂ =>
      W.compContinuousLinearMap
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) hh).trans (by rfl)
  apply nativeCoordinate_center_injective I (k+1) p
  change nativeCoordinate I (k+1) (nativeRawD I k a.val) p z =
    nativeCoordinate I (k+1) (0 : PointForms (M:=M) I (k+1)) p z
  rw [nativeCoordinate_nativeRawD I k a p z hz, nativeCoordinate_zero]
  have hh := he.fderivWithin_eq (𝕜 := ℝ) h0
  unfold extDerivWithin
  rw [hh,fderivWithin_const_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp
end Generic

open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceCapFilledSmoothManifold
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem filledD_supported (k : ℕ) (a : OmegaF x d n hn k)
    (ha : supportedInside x d n hn k a) :
    supportedInside x d n hn (k+1) (dFilled x d n hn k a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := SourceCapFilledHausdorff.capFilled_t2Space x d n
  obtain ⟨A,hA,hAO,hz⟩ := ha
  refine ⟨A,hA,hAO,?_⟩
  intro p hp
  exact nativeD_zero_of_local_zero (𝓡∂ 4) k a p
    (Filter.mem_of_superset (hA.isClosed.isOpen_compl.mem_nhds hp) (fun q hq => hz q hq))

def dFilledCompact (k : ℕ) : filledCompact x d n hn k →ₗ[ℂ] filledCompact x d n hn (k+1) :=
  ((dFilled x d n hn k).comp (filledCompact x d n hn k).subtype).codRestrict
    (filledCompact x d n hn (k+1)) (fun a => filledD_supported x d n hn k a.val a.property)

theorem restrictSupported_chain (k : ℕ) :
    (dCompact x d n hn k).comp (restrictSupported x d n hn k) =
      (restrictSupported x d n hn (k+1)).comp (dFilledCompact x d n hn k) := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  exact LinearMap.congr_fun (filledInteriorRestriction_chain x d n hn k) a.val

#print axioms nativeD_zero_of_local_zero
#print axioms restrictSupported_chain
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC08
