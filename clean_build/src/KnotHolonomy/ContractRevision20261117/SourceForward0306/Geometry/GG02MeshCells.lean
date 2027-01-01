import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02LengthReparam
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

def meshNode (n k : ℕ) : ℝ := (k:ℝ)/((n:ℝ)+1)

theorem actualMeshNode_strict (n k : ℕ) : meshNode n k<meshNode n (k+1) := by
  unfold meshNode
  apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
  exact_mod_cast Nat.lt_succ_self k

theorem actualMeshNode_mem (n k : ℕ) (hk : k≤n+1) : meshNode n k∈Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (Nat.cast_nonneg k) (by positivity)
  · apply (div_le_iff₀ (by positivity)).mpr
    have h : (k:ℝ)≤(n:ℝ)+1 := by exact_mod_cast hk
    simpa using h

theorem actualMeshNode_zero (n : ℕ) : meshNode n 0=0 := by simp [meshNode]
theorem actualMeshNode_terminal (n : ℕ) : meshNode n (n+1)=1 := by
  simp [meshNode,ne_of_gt (show (0:ℝ)<(n:ℝ)+1 by positivity)]

/-- The floor-defined interpolation is literally the chosen finite affine
piece on each open cell. Boundary values are treated separately, not silently
reassigned or differentiated through the floor. -/
theorem actualMesh_cell_readback (n k : ℕ) (s : ℝ)
    (hs : s∈Ioo (meshNode n k) (meshNode n (k+1))) :
    meshLeft n s=meshNode n k ∧ meshRight n s=meshNode n (k+1) := by
  have hp : (0:ℝ)<(n:ℝ)+1 := by positivity
  have hlo : (k:ℝ)<s*((n:ℝ)+1) := (div_lt_iff₀ hp).mp hs.1
  have hhi : s*((n:ℝ)+1)<(k:ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using (lt_div_iff₀ hp).mp hs.2
  have hf : ⌊s*((n:ℝ)+1)⌋=(k:ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast hlo.le,by exact_mod_cast hhi⟩
  constructor <;> simp [meshLeft,meshRight,meshNode,hf]

theorem actualMesh_cell_length (g : CoordinateMetric) (f : ℝ→Model 4) (n k : ℕ) :
    (∫s in meshNode n k..meshNode n (k+1),
      coordinateMetricSpeed g (actualMeshPosition f n s,actualChordVelocity f (meshLeft n s) (meshRight n s))) =
      segmentMetricLength g (f (meshNode n k)) (f (meshNode n (k+1))) := by
  have hab := actualMeshNode_strict n k
  rw [←actualCell_integral_length g f (meshNode n k) (meshNode n (k+1)) hab]
  apply intervalIntegral.integral_congr_ae
  have hb : ∀ᵐs:ℝ ∂volume,s≠meshNode n (k+1) := by simp [ae_iff]
  filter_upwards [hb] with s hsb
  intro hs
  have hsi : s∈Ioc (meshNode n k) (meshNode n (k+1)) := by
    simpa only [uIoc_of_le hab.le] using hs
  obtain ⟨hl,hr⟩ := actualMesh_cell_readback n k s ⟨hsi.1,lt_of_le_of_ne hsi.2 hsb⟩
  simp only [actualMeshPosition,hl,hr]
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMesh_cell_readback
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.actualMesh_cell_length
