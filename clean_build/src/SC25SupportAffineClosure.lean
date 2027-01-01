import SC25SupportConvexComparison

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set CategoryTheory Manifold
open scoped Simplicial ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapFilledChartedSpace SC20Actual AD02Reentry1015 AD03Reentry1023
open P013Actual P009Applications

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem localSmooth_affineClosed {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) : AffineClosed (localSmooth x d n hn ι) := by
  letI := capFilledChartedSpace x d n hn
  intro m k s hs v
  have H := smooth_affine_closed (Y:=SC01.Filled x d n) (𝓡∂4)
    SC20.actual AD01Data.actual
    ((TopCat.toSSet.map (TopCat.ofHom ι)).app _ s) hs v
  change (TopCat.toSSet.map (TopCat.ofHom ι)).app _ (originalAffineSingular s v) ∈
    (filledSmoothSingular x d n hn).obj _
  have he : (TopCat.toSSet.map (TopCat.ofHom ι)).app _ (originalAffineSingular s v) =
      originalAffineSingular ((TopCat.toSSet.map (TopCat.ofHom ι)).app _ s) v := by
    apply ((TopCat.of (SC01.Filled x d n)).toSSetObjEquiv _).injective
    ext w
    rfl
  rw [he]
  exact H

theorem localSmooth_full_quasiIso {X : Type} [TopologicalSpace X]
    (ι : C(X,SC01.Filled x d n)) {m : ℕ} (U : Fin m → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : ⋃ i, U i = univ) :
    QuasiIso (speciesFullAugmentation (localSmooth x d n hn ι) U) := by
  let K := localSmooth x d n hn ι
  have hK : AffineClosed K := localSmooth_affineClosed x d n hn ι
  let P := subdivisionPacket K hK
  exact species_full_quasiIso K hK P (smallApproximationPacket K hK P) U hU hcov

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
