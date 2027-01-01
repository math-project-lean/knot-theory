import KnotHolonomy.ContractRevision20261020.NativeFiniteTensoriality

/-! The finite-arity tensorial construction is continuous in the actual
tangent fibers. The proof expands only in the original native tangent frame,
using its genuine continuous coordinates; no auxiliary tangent norm is added. -/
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
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Every original tangent vector has its literal native-frame expansion. -/
theorem nativeTangentVector_frame_expansion (q : M) (v : TangentSpace (𝓡 n) q) :
    v = ∑ i : Fin n, tangentCoordinates q v i • tangentFrame q i := by
  have h := vector_eq_native_extension_sum q q
    (mem_baseSet_trivializationAt (Model n) (TangentSpace (𝓡 n)) q) v
  simpa only [FiberBundle.extend_apply_self, tangentCoordinates,
    Trivialization.continuousLinearEquivAt_apply] using h

/-- Multilinearity on the finite original tangent fibers implies
continuity, by their actual native frame expansion. -/
theorem nativeTangentMultilinearMap_continuous {p : ℕ} (q : M)
    (T : MultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W) :
    Continuous T := by
  classical
  have hexpression (v : Fin p → TangentSpace (𝓡 n) q) :
      T v = ∑ index : Fin p → Fin n,
        (∏ j : Fin p, tangentCoordinates q (v j) (index j)) •
          T (fun j => tangentFrame q (index j)) := by
    calc
      T v = T (fun j => ∑ i : Fin n, tangentCoordinates q (v j) i • tangentFrame q i) := by
        apply congrArg T
        funext j
        exact nativeTangentVector_frame_expansion q (v j)
      _ = ∑ index : Fin p → Fin n,
          T (fun j => tangentCoordinates q (v j) (index j) • tangentFrame q (index j)) :=
        T.map_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro index hindex
        exact T.map_smul_univ _ _
  have hcontinuous : Continuous (fun v : Fin p → TangentSpace (𝓡 n) q =>
      ∑ index : Fin p → Fin n,
        (∏ j : Fin p, tangentCoordinates q (v j) (index j)) •
          T (fun j => tangentFrame q (index j))) := by
    apply continuous_finsetSum
    intro index hindex
    apply Continuous.smul _ continuous_const
    apply continuous_finsetProd
    intro j hj
    have hv : Continuous (fun v : Fin p → TangentSpace (𝓡 n) q => v j) := continuous_apply j
    have h := (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) (index j)).comp
      ((tangentCoordinates q).continuous.comp hv)
    simpa only [Function.comp_def] using h
  exact hcontinuous.congr (fun v => (hexpression v).symm)

/-- The tensorial operation on ORIGINAL native extensions produces an
actual continuous multilinear tensor on the ORIGINAL tangent fibers. -/
def nativeTensorialContinuousMultilinearMap {p : ℕ} (q : M)
    (Phi : (Fin p → VectorField (n := n) (M := M)) → W)
    (hPhi : ∀ Z : Fin p → VectorField (n := n) (M := M),
      (∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
        (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) →
      ∀ slot : Fin p, TensorialAt (𝓡 n) (Model n) (fun X => Phi (Function.update Z slot X)) q) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p => TangentSpace (𝓡 n) q) W :=
  { nativeTensorialMultilinearMap q Phi hPhi with
    cont := nativeTangentMultilinearMap_continuous q (nativeTensorialMultilinearMap q Phi hPhi) }

theorem nativeTensorialContinuousMultilinearMap_apply {p : ℕ} (q : M)
    (Phi : (Fin p → VectorField (n := n) (M := M)) → W)
    (hPhi : ∀ Z : Fin p → VectorField (n := n) (M := M),
      (∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
        (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) →
      ∀ slot : Fin p, TensorialAt (𝓡 n) (Model n) (fun X => Phi (Function.update Z slot X)) q)
    (X : Fin p → VectorField (n := n) (M := M))
    (hX : ∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
      (fun x => (⟨x, X j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) :
    nativeTensorialContinuousMultilinearMap q Phi hPhi (fun j => X j q) = Phi X :=
  nativeTensorialMultilinearMap_apply q Phi hPhi X hX

theorem nativeTensorialContinuousMultilinearMap_native {p : ℕ} (q : M)
    (Phi : (Fin p → VectorField (n := n) (M := M)) → W)
    (hPhi : ∀ Z : Fin p → VectorField (n := n) (M := M),
      (∀ j, MDifferentiableAt (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, Model n))
        (fun x => (⟨x, Z j x⟩ : TotalSpace (Model n) (TangentSpace (𝓡 n)))) q) →
      ∀ slot : Fin p, TensorialAt (𝓡 n) (Model n) (fun X => Phi (Function.update Z slot X)) q)
    (v : Fin p → TangentSpace (𝓡 n) q) :
    nativeTensorialContinuousMultilinearMap q Phi hPhi v = Phi (nativeExtendFieldFamily q v) := rfl

end KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus
