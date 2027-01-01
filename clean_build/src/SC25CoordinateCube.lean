import SC25AffineCubeIntegral
import SC25SupportChartBox

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set MeasureTheory

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
open KnotHolonomy.Dots.SharedGeometry

theorem affine_unitCube_image (b : E4) (r : ℝ) (hr : 0 < r) :
    (fun y : IF01.Coordinates 4 => b + r • coordinatesToE4 y) '' Icc 0 1 =
      coordinateBox (fun i => b i) (fun i => b i + r) := by
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩ i
    change b i ≤ b i + r * u i ∧ b i + r * u i ≤ b i + r
    have h0 : 0 ≤ u i := hu.1 i
    have h1 : u i ≤ 1 := hu.2 i
    constructor <;> nlinarith
  · intro hz
    refine ⟨fun i => (z i - b i) / r,⟨?_,?_⟩,?_⟩
    · intro i
      exact div_nonneg (sub_nonneg.mpr (hz i).1) hr.le
    · intro i
      exact (div_le_one hr).mpr (by linarith [(hz i).2])
    · ext i
      change b i + r * ((z i - b i) / r) = z i
      field_simp
      <;> ring

def centeredCubeLower (c : E4) (r : ℝ) : Fin 4 → ℝ := fun i => c i - r
def centeredCubeUpper (c : E4) (r : ℝ) : Fin 4 → ℝ := fun i => c i + r
def centeredCubeOrigin (c : E4) (r : ℝ) : E4 := coordinatesToE4 (centeredCubeLower c r)

theorem centeredCube_image (c : E4) (r : ℝ) (hr : 0 < r) :
    (fun y : IF01.Coordinates 4 => centeredCubeOrigin c r + (2*r) • coordinatesToE4 y) '' Icc 0 1 =
      coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) := by
  rw [affine_unitCube_image _ _ (by positivity)]
  congr 1
  funext i
  change c i - r + 2*r = c i + r
  ring

theorem center_mem_coordinateCube (c : E4) (r : ℝ) (hr : 0 ≤ r) :
    c ∈ coordinateBox (centeredCubeLower c r) (centeredCubeUpper c r) := by
  intro i
  change c i - r ≤ c i ∧ c i ≤ c i + r
  constructor <;> linarith

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC25
