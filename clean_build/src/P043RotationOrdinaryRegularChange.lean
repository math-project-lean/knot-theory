import P043RotationOrdinaryParameter

/-! A genuine coordinate change from every fixed original regular native
chart into an actual normalized ordinary chart. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinaryParameter
open Geometry.GG02 Geometry.GG02.NormalizedFamily809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG06.Rescue809 GG08Reentry1032
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P026Ordinary KnotHolonomy.P002I02
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (q : capAttachmentOriginalPiece x d S.completion)
  (a : (retained949RegularChart x d n S q).domain)
  (p : Complement S.completion)

def regularChange : PartialDiffeomorph (𝓡 4) (𝓡 4) E4 E4 ∞ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  exact (originalRegularLocalChart S p).trans (parameter x d n S q a).symm

theorem regularChange_value (y : E4) :
    regularChange x d n S q a p y=(parameter x d n S q a).symm (originalRegularPoint S p y) := rfl

theorem regularChange_original (y : E4)
    (hy : y∈(regularChange x d n S q a p).source) :
    y∈originalRegularDomain S p := hy.1.2

theorem regularChange_square (y : E4)
    (hy : y∈(regularChange x d n S q a p).source) :
    ordinaryPoint x d S q a (regularChange x d n S q a p y)=originalRegularPoint S p y :=
  (parameter x d n S q a).right_inv hy.2

theorem regularChange_tangent (y : E4)
    (hy : y∈(regularChange x d n S q a p).source) (v : E4) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.completion.ambientT2
    mfderiv (𝓡 4) (𝓡 4) (ordinaryPoint x d S q a) (regularChange x d n S q a p y)
      (fderiv ℝ (regularChange x d n S q a p) y v)=originalPreferredChartTangentMap S p y v := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.completion.ambientT2
  let Z := regularChange x d n S q a p
  let P := parameter x d n S q a
  have he : (P ∘ Z)=ᶠ[𝓝 y] originalRegularLocalChart S p := by
    filter_upwards [Z.open_source.mem_nhds hy] with z hz
    exact P.right_inv hz.2
  have hP := P.mdifferentiableAt (by simp) (P.map_target hy.2)
  have hZ := Z.mdifferentiableAt (by simp) hy
  have hd := he.mfderiv_eq (I:=𝓡 4) (I':=𝓡 4)
  rw [mfderiv_comp y hP hZ,mfderiv_eq_fderiv] at hd
  exact congrArg (fun L : E4→L[ℝ]E4=>L v) hd

def regularWindow (β : ℝ) : Set E4 :=
  (regularChange x d n S q a p).source ∩
    regularChange x d n S q a p ⁻¹' (retained809OrdinaryNormalizedChart x d n S β q a).domain

theorem regularWindow_open (β : ℝ) : IsOpen (regularWindow x d n S q a p β) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  exact inter_mem ((regularChange x d n S q a p).open_source.mem_nhds hy.1)
    (((regularChange x d n S q a p).toOpenPartialHomeomorph.continuousOn.continuousAt
      ((regularChange x d n S q a p).open_source.mem_nhds hy.1)).preimage_mem_nhds
      ((retained809OrdinaryNormalizedChart x d n S β q a).domain_open.mem_nhds hy.2))

theorem regularWindow_center (β : ℝ) (y z : E4)
    (hy : y∈originalRegularDomain S p)
    (hz : z∈(retained809OrdinaryNormalizedChart x d n S β q a).domain)
    (hp : ordinaryPoint x d S q a z=originalRegularPoint S p y) :
    y∈regularWindow x d n S q a p β := by
  have hs := parameter_source x d n S q a β z hz
  have ht : originalRegularPoint S p y∈(parameter x d n S q a).target :=
    hp ▸ (parameter x d n S q a).map_source hs
  refine ⟨⟨originalRegularLocalChart_mem S p y hy,ht⟩,?_⟩
  have he : regularChange x d n S q a p y=z :=
    (congrArg (parameter x d n S q a).symm hp.symm).trans
      ((parameter x d n S q a).left_inv hs)
  exact Eq.mpr (congrArg (fun w=>w∈(retained809OrdinaryNormalizedChart x d n S β q a).domain) he) hz

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationOrdinaryParameter
