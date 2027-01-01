import P043CoreCapCylinderAlternatingTransport
import P039ActualCapHodge
import P037BandFieldBase

/-! Genuine self-duality is propagated between the actual positive native
charts at the same point using the preserved Hodge arrow law. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open Set Function Filter Bundle Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderHodgeCover
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open P037OriginalFlat P037NativeAtlas P037Hodge P037BandFields

universe u v w r
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {n : ℕ}
  (S : ASDSetup.Raw.{u} d.disk n x.omega) [NeZero n]
  (hS : S.GeometryConditions) (hAb : AbelianBoundary S) (anchor : Circle)
  {M ι : Type v} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type r} [TopologicalSpace H] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H)
  (C : ι→PartialDiffeomorph I 𝓘(ℝ,NativeE 4) M (NativeE 4) ∞)
  (covers : ∀p : M,∃i,p∈(C i).source)

local notation "A" => ofDiffeomorphicCover I C covers
local notation "V" => nativeFibres x d S hS hAb anchor A
local notation "B" => nativeCoefficients x d S hS hAb anchor A
local notation "Ra" => nativeAlternating x d S hS hAb anchor A 2

variable (L : NativeAtlasLaws (ofDiffeomorphicCover I C covers))
  (g : NativeMetricData (ofDiffeomorphicCover I C covers))
  (s : ActualNativeCores.TwoForm (ofDiffeomorphicCover I C covers)
    (nativeFibres x d S hS hAb anchor (ofDiffeomorphicCover I C covers))
    (nativeCoefficients x d S hS hAb anchor (ofDiffeomorphicCover I C covers))
    (nativeAlternating x d S hS hAb anchor (ofDiffeomorphicCover I C covers) 2))

include L in
theorem at_point (p : M) (i j : ι) (hi : p∈(C i).source) (hj : p∈(C j).source)
    (hsd : calibratedHodge nativeBasis (g.tensor i (C i p)) 1 (s.val i (C i p))=s.val i (C i p)) :
    calibratedHodge nativeBasis (g.tensor j (C j p)) 1 (s.val j (C j p))=s.val j (C j p) := by
  have hz : C i p∈(overlap I C i j).source := by
    refine ⟨(C i).map_source hi,?_⟩
    change (C i).symm (C i p)∈(C j).source
    exact (congrArg (fun q : M=>q∈(C j).source) ((C i).left_inv hi)).mpr hj
  have hv : overlap I C i j (C i p)=C j p := by
    change C j ((C i).symm (C i p))=C j p
    exact congrArg (fun q : M=>C j q) ((C i).left_inv hi)
  have hc := (NativeCompactCore.core_compatible s).2 (i,j) (C i p) hz
  have hh := nativeHodge2_arrow x d S hS hAb anchor A L g nativeBasis (i,j) (C i p) hz (s.val i (C i p))
  change calibratedHodge nativeBasis (g.tensor j (overlap I C i j (C i p))) 1
      ((Ra).overlap (i,j) (C i p) (s.val i (C i p)))=
    (Ra).overlap (i,j) (C i p)
      (calibratedHodge nativeBasis (g.tensor i (C i p)) 1 (s.val i (C i p))) at hh
  change s.val j (overlap I C i j (C i p))=(Ra).overlap (i,j) (C i p) (s.val i (C i p)) at hc
  rw [hsd,←hc,hv] at hh
  exact hh

include L in
theorem on_cover
    (hsd : ∀p,∃i,p∈(C i).source ∧
      calibratedHodge nativeBasis (g.tensor i (C i p)) 1 (s.val i (C i p))=s.val i (C i p)) :
    ∀i z,z∈(C i).target→calibratedHodge nativeBasis (g.tensor i z) 1 (s.val i z)=s.val i z := by
  intro j z hz
  obtain ⟨i,hi,hstar⟩ := hsd ((C j).symm z)
  have hh := at_point x d S hS hAb anchor I C covers L g s ((C j).symm z) i j hi
    ((C j).map_target hz) hstar
  exact (congrArg (fun a : NativeE 4=>
    calibratedHodge nativeBasis (g.tensor j a) 1 (s.val j a)=s.val j a)
    ((C j).right_inv hz)).mp hh

#print axioms at_point
#print axioms on_cover
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043CoreCapCylinderHodgeCover
