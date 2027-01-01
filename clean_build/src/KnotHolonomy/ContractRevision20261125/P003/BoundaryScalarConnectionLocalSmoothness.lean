import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalScalarConnection
import KnotHolonomy.ContractRevision20261125.P003.BoundaryOrderedJetReadback

/-! Local regularity of the actual original boundary scalar connection.
The original boundary connection is used without an auxiliary connection
field. A local scalar germ is extended by the already proved original
adjoint-section germ construction, then connection locality removes it. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryScalarConnectionLocalSmoothness
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development
open SingularAnalysis.SU2HilbertTrace
open BoundaryEndAdjointConnection BoundaryLocalScalarConnection BoundaryScalarConnectionReadback
open BoundaryOrderedJetReadback

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}

theorem boundary_connection_contMDiffOn (S : ASDSetup.Raw.{u} d n omega) (side : Bool)
    (V : Set (Complement (ASDGeometry.endKnot (K := K) side))) (hV : IsOpen V)
    (f : Complement (ASDGeometry.endKnot (K := K) side) → HilbertSU2)
    (X : CovariantSobolev.VectorField (n := 3)
      (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ f V) (hX : SmoothVectorOn V X) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞
      (fun q => GaugeGeometry.hilbertNativeAdjointConnection (𝓡 3) (S.boundary side).val
        (S.boundary side).property.1 f q (X q)) V := by
  intro q hq
  let t : Completion.PositiveTime := ⟨2, by change (0 : ℝ) < 2; norm_num⟩
  obtain ⟨T,hT,hg⟩ := exists_smooth_boundary_germ_on S.bundle S.adjoint side t q f V hV hq hf
  let g := boundaryAdjointSection S.bundle side t T
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ,HilbertSU2) ∞ g :=
    boundaryAdjointSection_contMDiff S.bundle S.adjoint side t T hT
  have he := GaugeGeometry.hilbertNativeAdjointConnection_evaluation_contMDiff (𝓡 3)
    (S.boundary side).val (S.boundary side).property.1 (S.boundary side).property.2 g hgs
  have hs := he.contMDiffAt.comp q (hX.contMDiffAt (hV.mem_nhds hq))
  apply (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hg.eventuallyEq_nhds] with r hr
  exact original_connection_germ S side f g r hr.symm (X r)

#print axioms boundary_connection_contMDiffOn

end KnotHolonomy.ContractRevision20261125.P003.BoundaryScalarConnectionLocalSmoothness
