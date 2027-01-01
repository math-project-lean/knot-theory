import KnotHolonomy.ContractRevision20261109.SourceCapRawNormalPair

/-! The SAME original SOURCE raw-space embedding is the endpoint of an
internally supplied identity-start sphere motion applied to the original
oriented stereographic chart. No ambient sign or knot is changed. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function Topology Manifold
open scoped unitInterval Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCapRawSphereMotion
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry KnotHolonomy.Family DoubleTwistSeifertPositiveBandSurface
open SourceEndpointContracts SourceRawComplementGeometry SourceActualCapCoorientation
open SourceCapRawOffsetRibbon

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capOriginalSourceMotion : TauCeti.Diffeotopy (𝓡 3) ∞ S3 :=
  Classical.choose ((mk_eq_mk_iff
    (OrientedDoubleTwistEmbedding.actualRepresentative x.m) d.representative).mp
      d.knot_eq.symm)

theorem capOriginalSourceMotion_final : (capOriginalSourceMotion x d).final=actualSourceAmbient x d := rfl

def capRawSphereMotion : TauCeti.Diffeotopy (𝓡 3) ∞ S3 :=
  (originalSphereMotion x.m (capRawPositive x)).symm.trans (capOriginalSourceMotion x d)

def capRawSphereFamily : C(I×Space,S3) where
  toFun q:=capRawSphereMotion x d (q.1,OrientedSphereChart.embedding q.2)
  continuous_toFun:=(capRawSphereMotion x d).contMDiff.continuous.comp
    (continuous_fst.prodMk (OrientedSphereChart.embedding.contMDiff.continuous.comp continuous_snd))

theorem capRawSphereFamily_zero (z : Space) :
    capRawSphereFamily x d (0,z)=OrientedSphereChart.embedding z :=
  (capRawSphereMotion x d).apply_zero _

theorem capRawSphereFamily_one (z : Space) :
    capRawSphereFamily x d (1,z)=capRawSphereEmbedding x d z := by
  change (capRawSphereMotion x d).final (OrientedSphereChart.embedding z)=_
  rw [capRawSphereMotion,TauCeti.Diffeotopy.final_trans,TauCeti.Diffeotopy.final_symm]
  rfl

theorem capRawSphereFamily_injective (s : I) : Injective (fun z=>capRawSphereFamily x d (s,z)) :=
  ((capRawSphereMotion x d).timeSlice s).injective.comp OrientedSphereChart.chartMap_injective

#print axioms capRawSphereFamily_one
#print axioms capRawSphereFamily_injective
end KnotHolonomy.ContractRevision20261109.SourceCapRawSphereMotion
