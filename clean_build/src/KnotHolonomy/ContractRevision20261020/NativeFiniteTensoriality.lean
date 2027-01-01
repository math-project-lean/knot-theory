import KnotHolonomy.ContractRevision20261020.NativeTensorStepAction

/-! Finite-arity tensoriality on the original tangent fields. The pointwise
multilinear map is constructed by the original FiberBundle.extend, and is
proved to agree with the same operation on every genuinely differentiable
field family. This is the finite-arity form of mathlib's TensorialAt criterion. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold Filter
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M]
  {W : Type*} [AddCommGroup W] [Module ℝ W]

def nativeExtendFieldFamily {p : ℕ} (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) : Fin p → VectorField (n := n) (M := M) :=
  fun j => FiberBundle.extend (Model n) (v j)

theorem nativeExtendFieldFamily_update {p : ℕ} (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) (slot : Fin p)
    (w : TangentSpace (𝓡 n) q) :
    nativeExtendFieldFamily q (Function.update v slot w) =
      Function.update (nativeExtendFieldFamily q v) slot (FiberBundle.extend (Model n) w) := by
  classical
  funext j
  by_cases h : j = slot
  · subst j
    simp only [nativeExtendFieldFamily, Function.update_self]
  · simp only [nativeExtendFieldFamily, Function.update_of_ne h]

theorem nativeExtendFieldFamily_mdifferentiableAt {p : ℕ} (q : M)
    (v : Fin p → TangentSpace (𝓡 n) q) (j : Fin p) :
    MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, nativeExtendFieldFamily q v j x⟩ :
        TotalSpace (Model n) (TangentSpace (𝓡 n)))) q :=
  FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) (v j)

/-- Tensoriality in each of the finitely many original field slots gives
pointwise dependence on the same entire family of tangent values. -/
theorem nativeFiniteTensorial_pointwise {p : ℕ} (q : M)
    (Phi : (Fin p → VectorField (n := n) (M := M)) → W)
    (hPhi : ∀ Z : Fin p → VectorField (n := n) (M := M),
      (∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
        (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) →
      ∀ slot : Fin p, TensorialAt (𝓡 n) (Model n) (fun X => Phi (Function.update Z slot X)) q)
    (X Y : Fin p → VectorField (n := n) (M := M))
    (hX : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hY : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, Y j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q)
    (hXY : ∀ j, X j q = Y j q) : Phi X = Phi Y := by
  classical
  have hreplace (s : Finset (Fin p)) :
      Phi (fun j => if j ∈ s then Y j else X j) = Phi X := by
    induction s using Finset.induction with
    | empty => simp only [Finset.notMem_empty, if_false]
    | insert slot s hslot ih =>
        let Z : Fin p → VectorField (n := n) (M := M) :=
          fun j => if j ∈ s then Y j else X j
        have hZ (j : Fin p) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
            (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q := by
          by_cases hj : j ∈ s
          · simpa only [Z, if_pos hj] using hY j
          · simpa only [Z, if_neg hj] using hX j
        have hpoint : Y slot q = Z slot q := by
          simpa only [Z, if_neg hslot] using (hXY slot).symm
        have h := (hPhi Z hZ slot).pointwise (hY slot) (hZ slot) hpoint
        have hinsert : (fun j => if j ∈ insert slot s then Y j else X j) =
            Function.update Z slot (Y slot) := by
          funext j
          by_cases hj : j = slot
          · subst j
            simp only [Finset.mem_insert_self, if_true, Function.update_self]
          · simp only [Finset.mem_insert, hj, false_or, Function.update_of_ne hj, Z]
        rw [hinsert, h, Function.update_eq_self]
        exact ih
  have h := hreplace Finset.univ
  simpa only [Finset.mem_univ, if_true] using h.symm

/-- The actual pointwise operation on native extensions is a multilinear
map on the original tangent fibers, with every field slot retained. -/
def nativeTensorialMultilinearMap {p : ℕ} (q : M)
    (Phi : (Fin p → VectorField (n := n) (M := M)) → W)
    (hPhi : ∀ Z : Fin p → VectorField (n := n) (M := M),
      (∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
        (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) →
      ∀ slot : Fin p, TensorialAt (𝓡 n) (Model n) (fun X => Phi (Function.update Z slot X)) q) :
    MultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W :=
  MultilinearMap.mk' (fun v => Phi (nativeExtendFieldFamily q v)) (by
    intro v slot u w
    classical
    change Phi (nativeExtendFieldFamily q (Function.update v slot (u + w))) =
      Phi (nativeExtendFieldFamily q (Function.update v slot u)) +
        Phi (nativeExtendFieldFamily q (Function.update v slot w))
    simp only [nativeExtendFieldFamily_update]
    have ht := hPhi (nativeExtendFieldFamily q v) (nativeExtendFieldFamily_mdifferentiableAt q v) slot
    have hu := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) u
    have hw := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) w
    calc
      _ = Phi (Function.update (nativeExtendFieldFamily q v) slot
          (FiberBundle.extend (Model n) u + FiberBundle.extend (Model n) w)) :=
        ht.pointwise (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) (u + w))
          (mdifferentiableAt_add_section hu hw) (by simp)
      _ = _ := ht.add hu hw) (by
    intro v slot c w
    classical
    change Phi (nativeExtendFieldFamily q (Function.update v slot (c • w))) =
      c • Phi (nativeExtendFieldFamily q (Function.update v slot w))
    simp only [nativeExtendFieldFamily_update]
    have ht := hPhi (nativeExtendFieldFamily q v) (nativeExtendFieldFamily_mdifferentiableAt q v) slot
    have hw := FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) w
    have hc : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun _ : M => c) q := mdifferentiableAt_const
    calc
      _ = Phi (Function.update (nativeExtendFieldFamily q v) slot
          ((fun _ : M => c) • FiberBundle.extend (Model n) w)) :=
        ht.pointwise (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) (c • w))
          (hc.smul_section hw) (by simp)
      _ = _ := ht.smul hc hw)

theorem nativeTensorialMultilinearMap_apply {p : ℕ} (q : M)
    (Phi : (Fin p → VectorField (n := n) (M := M)) → W)
    (hPhi : ∀ Z : Fin p → VectorField (n := n) (M := M),
      (∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
        (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) →
      ∀ slot : Fin p, TensorialAt (𝓡 n) (Model n) (fun X => Phi (Function.update Z slot X)) q)
    (X : Fin p → VectorField (n := n) (M := M))
    (hX : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    nativeTensorialMultilinearMap q Phi hPhi (fun j => X j q) = Phi X := by
  apply nativeFiniteTensorial_pointwise q Phi hPhi
    (nativeExtendFieldFamily q (fun j => X j q)) X
    (nativeExtendFieldFamily_mdifferentiableAt q (fun j => X j q)) hX
  intro j
  exact FiberBundle.extend_apply_self (Model n) (X j q)

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
