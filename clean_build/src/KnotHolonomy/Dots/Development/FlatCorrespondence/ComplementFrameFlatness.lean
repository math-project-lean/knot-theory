import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeFrameConnection
import KnotHolonomy.Dots.Development.FlatCorrespondence.ParallelFrameLocalCurvature
import KnotHolonomy.Dots.Development.FlatCorrespondence.ManifoldCover
import KnotHolonomy.Dots.Development.ManifoldConnections.ComplementRegularity
import KnotHolonomy.Dots.Development.ManifoldConnections.CurvatureTensor

/-! Compatible actual complement frames construct an original smooth flat
connection. Flatness is proved in the actual inverse charts from the native PDE. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle NormedSpace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

/-- The actual native frame PDE becomes the literal coordinate parallel PDE
by the true inverse-chart chain rule on its genuine domain. -/
theorem complementChartFrame_PDE (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (F : Complement K → SU2)
    (a : Complement K) {y : ComplementCoordinates} (hy : y ∈ (extChartAt (𝓡 3) a).target)
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2) (fun z => (F z : Matrix2))
      ((extChartAt (𝓡 3) a).symm y))
    (hPDE : ∀ v : TangentSpace (𝓡 3) ((extChartAt (𝓡 3) a).symm y),
      mvfderiv (𝓡 3) (fun z => (F z : Matrix2)) ((extChartAt (𝓡 3) a).symm y) v =
        -(A ((extChartAt (𝓡 3) a).symm y) v * (F ((extChartAt (𝓡 3) a).symm y) : Matrix2)))
    (v : ComplementCoordinates) :
    fderiv ℝ (fun z => (F ((extChartAt (𝓡 3) a).symm z) : Matrix2)) y v =
      -(complementChartForm K A a y v * (F ((extChartAt (𝓡 3) a).symm y) : Matrix2)) := by
  have hc := congrArg
    (fun L : TangentSpace 𝓘(ℝ, ComplementCoordinates) y →L[ℝ] Matrix2 =>
      L ((fromTangentSpace (𝕜 := ℝ) y).symm v))
    (mvfderiv_comp y hF ((complementChartInverse_contMDiffAt K a hy).mdifferentiableAt (by simp)))
  rw [mvfderiv_eq_fderiv] at hc
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hc
  exact hc.trans (hPDE _)

/-- A genuine native smooth parallel frame on an actual neighborhood forces
the existing original complement curvature tensor to vanish at its point. -/
theorem complementCurvature_zero_of_nativeFrame (K : Representative)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K))
    (hA : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (F : Complement K → SU2) (s : Set (Complement K)) (hs : IsOpen s)
    (hF : ContMDiffOn (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun y => (F y : Matrix2)) s)
    (hPDE : ∀ y ∈ s, ∀ v : TangentSpace (𝓡 3) y,
      mvfderiv (𝓡 3) (fun z => (F z : Matrix2)) y v = -(A y v * (F y : Matrix2)))
    {x : Complement K} (hx : x ∈ s) : complementCurvature K A x = 0 := by
  let c := extChartAt (𝓡 3) x x
  have hc : c ∈ (extChartAt (𝓡 3) x).target := mem_extChartAt_target x
  have hi := complementChartInverse_contMDiffAt K x hc
  have hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun y => (F y : Matrix2))
      ((extChartAt (𝓡 3) x).symm c) := by
    simpa only [c, extChartAt_to_inv] using (hF x hx).contMDiffAt (hs.mem_nhds hx)
  have hfc : ContDiffAt ℝ 2 (fun y => (F ((extChartAt (𝓡 3) x).symm y) : Matrix2)) c :=
    (hf.comp c hi).contDiffAt.of_le (by norm_num)
  have hp : ∀ᶠ y in 𝓝 c, ∀ v : ComplementCoordinates,
      fderiv ℝ (fun z => (F ((extChartAt (𝓡 3) x).symm z) : Matrix2)) y v =
        -(complementChartForm K A x y v * (F ((extChartAt (𝓡 3) x).symm y) : Matrix2)) := by
    have hs' : s ∈ 𝓝 ((extChartAt (𝓡 3) x).symm c) := by
      simpa only [c, extChartAt_to_inv] using hs.mem_nhds hx
    filter_upwards [hi.continuousAt.eventually hs', (isOpen_extChartAt_target x).mem_nhds hc] with y hy hyt
    intro v
    exact complementChartFrame_PDE K A F x hyt
      (((hF _ hy).contMDiffAt (hs.mem_nhds hy)).mdifferentiableAt (by simp)) (hPDE _ hy) v
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  exact matrixFormCurvature_zero_of_parallelFrame_germ (complementChartForm K A x)
    (fun y => F ((extChartAt (𝓡 3) x).symm y))
    ((complementChartForm_contDiffAt K A hA x hc).differentiableAt (by simp)) hfc hp _ _

local instance frameFlatnessComplement_locallyPathConnected (K : Representative) :
    LocallyPathConnectedSpace (Complement K) := complement_locallyPathConnected K

/-- The original connection actually constructed from compatible smooth
complement frames has zero literal complementCurvature everywhere. -/
theorem nativeFrameConnection_complement_flat (K : Representative)
    {ι : Type*} {b : Complement K} (C : SimplyConnectedOpenCover (Complement K) ι)
    (p : (x : Complement K) → Path.Homotopic.Quotient b x)
    (ρ : FundamentalGroup (Complement K) b →* SU2) (F : ι → Complement K → SU2)
    (hF : ∀ i j y, F j y * representationTransition C p ρ i j y = F i y)
    (hreg : ∀ i, ContMDiffOn (𝓡 3) 𝓘(ℝ, Matrix2) ∞ (fun x => (F i x : Matrix2)) (C.baseSet i))
    (x : Complement K) : complementCurvature K (nativeFrameConnection (𝓡 3) C F) x = 0 := by
  have hd : ∀ i y, y ∈ C.baseSet i →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2) (fun z => (F i z : Matrix2)) y :=
    fun i y hy => ((hreg i y hy).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hy)).mdifferentiableAt (by simp)
  exact complementCurvature_zero_of_nativeFrame K _
    (nativeFrameConnection_contMDiff (𝓡 3) C p ρ F hF hreg) (F (C.indexAt x))
    (C.baseSet (C.indexAt x)) (C.isOpen_baseSet _) (hreg _)
    (fun y hy v => nativeFrameConnection_frame_PDE (𝓡 3) C p ρ F hF hd (C.indexAt x) hy v)
    (C.mem_baseSet_at x)

end KnotHolonomy.Dots.Development.FlatCorrespondence
