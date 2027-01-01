import PD031024HomologyCapV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
private theorem prev_index (k : ℕ) : (ComplexShape.down ℕ).prev k=k+1 :=
  (ComplexShape.down ℕ).prev_eq' (by simp)
private theorem next_index (k : ℕ) : (ComplexShape.down ℕ).next k=k-1 := by
  cases k with
  | zero => exact (ComplexShape.down ℕ).next_eq_self' 0 (by intro k; simp)
  | succ k => exact (ComplexShape.down ℕ).next_eq' (by simp)

def cycleClass (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (k : ℕ) {T : ModuleCat.{0} ℚ}
    (x : T ⟶ K.X k) (hx : x ≫ K.d k (k-1)=0) : T ⟶ K.homology k :=
  (K.sc' (k+1) k (k-1)).liftCycles x hx ≫ (K.sc' (k+1) k (k-1)).homologyπ ≫
    (K.homologyIsoSc' (k+1) k (k-1) (prev_index k) (next_index k)).inv

theorem cycleClass_boundary_change (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (k : ℕ)
    {T : ModuleCat.{0} ℚ} (x y : T ⟶ K.X k)
    (hx : x ≫ K.d k (k-1)=0) (hy : y ≫ K.d k (k-1)=0)
    (w : T ⟶ K.X (k+1)) (h : x = y + w ≫ K.d (k+1) k) :
    cycleClass K k x hx = cycleClass K k y hy := by
  have he := (ShortComplex.liftCycles_comp_homologyπ_eq_iff_up_to_refinements
    (S:=K.sc' (k+1) k (k-1)) x y hx hy).mpr
    ⟨T,𝟙 T,inferInstance,w,by
      change (𝟙 T) ≫ x = (𝟙 T) ≫ y + w ≫ K.d (k+1) k
      simpa only [Category.id_comp] using h⟩
  exact congrArg (fun z => z ≫ (K.homologyIsoSc' (k+1) k (k-1) (prev_index k) (next_index k)).inv) he

/-- Every genuine map out of homology, in particular the constructed public cap,
is independent of changing a cycle by the actual next differential. -/
theorem cycleClass_map_boundary_change (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (k : ℕ)
    {T V : ModuleCat.{0} ℚ} (F : K.homology k ⟶ V) (x y : T ⟶ K.X k)
    (hx : x ≫ K.d k (k-1)=0) (hy : y ≫ K.d k (k-1)=0)
    (w : T ⟶ K.X (k+1)) (h : x = y + w ≫ K.d (k+1) k) :
    cycleClass K k x hx ≫ F = cycleClass K k y hy ≫ F := by
  rw [cycleClass_boundary_change K k x y hx hy w h]
#print axioms cycleClass_map_boundary_change
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD03Reentry1024
