import ChartConeLift036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import SurfaceJoin036
import TwoLinear036
import SectionPath036
import ClassEquivalence036
import PointSplit036
import NativeChain036
import SurfaceRep036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import CrossInduction036
import CastTwo036
import FrameMarked036
import UnitCup036
import ChartRay036
import BallAngles036
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology CategoryTheory CategoryTheory.Limits
open scoped Topology Simplicial ContDiff
namespace Knot036.Box
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open SC20Actual AD01Reentry1013 AD01Reentry1014 AD02Reentry1015 AD03Reentry1023 P009Relative
open Knot036.Chains OX07 SC24 SC22R1 SC25
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261110.SourceOriginalRationalAWCap001
open DifferentialGeometry.Topology
open scoped Manifold

open Manifold Knot036.Chart
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P040FourOrientation
local notation "I₄" => 𝓘(ℝ, Plane)
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Plane X] [IsManifold I₄ ∞ X]

private theorem through_cone (e : OpenPartialHomeomorph Plane X)
    (k : OpenPartialHomeomorph Plane Plane) (c : Plane) (hc : c ∈ k.source)
    (hs : k c ∈ e.source) (hd : DifferentiableAt ℝ (k : Plane → Plane) c)
    (hdet : 0 < (fderiv ℝ (k : Plane → Plane) c).det) :
    let g := k.trans e
    let p := g c
    ∀ (hp : p ∈ g.target) (he : p ∈ e.target),
    PD05.physicalChartToZero 4 g.symm p hp = PD05.physicalChartToZero 4 e.symm p he := by
  intro g p hp he
  apply PD06.pointRead_eq_of_positive4
  all_goals
    have hbase : g.symm p = c := g.left_inv ⟨hc,hs⟩
    have hE : (PD05.actualRelativeChartOverlap g.symm e.symm : Plane → Plane)
        =ᶠ[𝓝 c] (k : Plane → Plane) := by
      filter_upwards [g.open_source.mem_nhds (show c ∈ g.source from ⟨hc,hs⟩)] with y hy
      exact e.left_inv hy.2
    rw [show (g.symm p : Plane) = c from hbase]
  · exact hd.congr_of_eventuallyEq hE
  · rw [hE.fderiv_eq]
    exact hdet

theorem cone_regular {n : ℕ} (hn : 0 < n) (O : SmoothOrientation (n:=4) X)
    (π₀ : Plane → X) (e : PartialDiffeomorph I₄ I₄ Plane X ∞)
    (hπ : anchored n π₀ 0 e)
    (h0 : frameTest (O.topForm (π₀ (axisBase 0)))
      (show TangentMat from mfderiv I₄ I₄ e.symm (π₀ (axisBase 0))))
    (U : Set Plane) (hU : U ∈ 𝓝 (axisBase 0)) :
    ∃ (c : Plane) (k : OpenPartialHomeomorph X Plane), c ∈ U ∧ c ∈ k.target ∧
      (∀ᶠ y in 𝓝 c, k.symm y = π₀ y) ∧
      ∃ hk : π₀ c ∈ k.source, PD05.physicalChartToZero 4 (fourPointChart O (π₀ c)) (π₀ c)
        (fourPointChart_source O (π₀ c)) = PD05.physicalChartToZero 4 k (π₀ c) hk := by
  let q := axisBase 0
  let b := e.toOpenPartialHomeomorph
  have hq : q ∈ b.source := hπ.1
  have hπq : π₀ q = b q := anchor_value hπ
  have hbase : coneModel n q = q := by
    have hqz : q = 0 := map_zero inclAxis
    rw [coneModel,hqz,map_zero,map_zero,cone_zero,show axisBase 0 = 0 from hqz,
      show axisNorm 0 = 0 from map_zero inclNorm,zero_add]
  have hcn : Continuous (coneModel n) :=
    (axisBase_continuous.comp planeFirst.continuous).add
      (axisNorm_continuous.comp ((cone_continuous n hn).comp planeLast.continuous))
  have ht : Tendsto (coneModel n) (𝓝 q) (𝓝 q) := by
    simpa only [hbase] using (hcn.tendsto q)
  have hmain : ∀ᶠ y in 𝓝 q, frameTest (O.topForm (b (coneModel n y)))
      (show TangentMat from mfderiv I₄ I₄ e.symm (b (coneModel n y))) := by
    have hh := (b.continuousAt hq).tendsto.comp ht
    rw [show π₀ (axisBase 0) = b q from hπq] at h0
    exact (hh.eventually (frame_test_local O e (b q) (b.map_source hq))).mono
      (fun y hy => hy.mpr h0)
  obtain ⟨W,hW,hWo,hqw⟩ := mem_nhds_iff.mp hπ.2
  have hmem : ∀ᶠ y in 𝓝 q, y ∈ U ∧ y ∈ W ∧ coneModel n y ∈ b.source ∧
      frameTest (O.topForm (b (coneModel n y)))
        (show TangentMat from mfderiv I₄ I₄ e.symm (b (coneModel n y))) :=
    (show ∀ᶠ y in 𝓝 q, y ∈ U from hU).and
      ((hWo.eventually_mem hqw).and ((ht.eventually (b.open_source.eventually_mem hq)).and hmain))
  obtain ⟨c,k,⟨hc,hcW,hcs,hfr⟩,hck,hk,hd,hdet⟩ := cone_lift n hn _ hmem
  let g := k.trans b
  have hp : k c ∈ b.source := (hk c).symm ▸ hcs
  have hpp : g c ∈ g.target := g.map_source ⟨hck,hp⟩
  have hpc : ∀ᶠ y in 𝓝 c, g y = π₀ y := by
    filter_upwards [hWo.mem_nhds hcW] with y hy
    exact (congrArg b (hk y)).trans (hW hy).symm
  refine ⟨c,g.symm,hc,⟨hck,hp⟩,hpc,?_⟩
  rw [← hpc.self_of_nhds]
  have hgt : g c ∈ b.target := b.map_source hp
  refine ⟨hpp,(frame_marked O e (g c) hgt ?_).trans
    (through_cone b k c hck hp hd hdet hpp hgt).symm⟩
  rw [show g c = b (coneModel n c) from congrArg b (hk c)]
  exact hfr

#print axioms cone_regular
end Knot036.Box
end
