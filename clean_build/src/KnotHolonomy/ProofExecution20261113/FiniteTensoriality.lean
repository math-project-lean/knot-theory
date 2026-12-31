import KnotHolonomy.FullContracts20261013.CovariantSobolev
import Mathlib.Geometry.Manifold.VectorBundle.Tensoriality

noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
run_cmd Lean.logInfo "FINITE_TENSORIALITY:BEGIN_NOT_PASS"

namespace KnotHolonomy.ProofExecution20261113.FiniteTensoriality
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013.CovariantSobolev
universe u v
variable {n k : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
  [IsManifold (𝓡 n) ∞ M] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

def SeparatelyTensorial (q : M) (P : (Fin k → VectorField (n := n) (M := M)) → F) : Prop :=
  ∀ X, (∀ i, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
    (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 n) M)) q) → ∀ i,
    TensorialAt (𝓡 n) (Model n) (fun Y => P (Function.update X i Y)) q

theorem separatelyTensorial_iff (q : M)
    (P : (Fin k → VectorField (n := n) (M := M)) → F) :
    SeparatelyTensorial q P ↔ ∀ X, (∀ i, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
    (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 n) M)) q) → ∀ i,
    TensorialAt (𝓡 n) (Model n) (fun Y => P (Function.update X i Y)) q := Iff.rfl

def pointTensor (q : M) (P : (Fin k → VectorField (n := n) (M := M)) → F) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 n) q) F :=
  ∑ β : Fin k → Fin n,
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
      (fun i => ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord (β i)).toContinuousLinearMap.comp
        (tangentCoordinates q).toContinuousLinearMap)).smulRight
      (P (fun i => FiberBundle.extend (Model n) (tangentFrame q (β i))))

run_cmd Lean.logInfo "FINITE_TENSORIALITY:INTERPOLATION_NOT_PASS"

private theorem pointwise_tuple (q : M)
    (P : (Fin k → VectorField (n := n) (M := M)) → F)
    (hSep : SeparatelyTensorial q P)
    (X Y : Fin k → VectorField (n := n) (M := M))
    (hX : ∀ i, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 n) M)) q)
    (hY : ∀ i, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 n) M)) q)
    (hEq : ∀ i, X i q = Y i q) : P X = P Y := by
  classical
  let mix : Finset (Fin k) → Fin k → VectorField (n := n) (M := M) :=
    fun s i => if i ∈ s then Y i else X i
  have hmix (s : Finset (Fin k)) (i : Fin k) :
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent
        (fun x => (⟨x, mix s i x⟩ : TangentBundle (𝓡 n) M)) q := by
    dsimp [mix]
    split_ifs <;> first | exact hY i | exact hX i
  have aux (s : Finset (Fin k)) : P (mix s) = P X := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert a s ha ih =>
      have heq : mix (insert a s) = Function.update (mix s) a (Y a) := by
        funext i
        by_cases hi : i = a
        · subst i; simp [mix]
        · simp [mix, hi]
      have hup : Function.update (mix s) a (X a) = mix s := by
        apply Function.update_eq_self_iff.mpr
        simp [mix, ha]
      calc
        P (mix (insert a s)) = P (Function.update (mix s) a (Y a)) := by rw [heq]
        _ = P (Function.update (mix s) a (X a)) :=
          (hSep (mix s) (hmix s) a).pointwise (hY a) (hX a) (hEq a).symm
        _ = P (mix s) := by rw [hup]
        _ = P X := ih
  simpa [mix] using (aux Finset.univ).symm

-- Native extensions need not be globally linear. Compare their values at q first.
private def pointMultilinear (q : M)
    (P : (Fin k → VectorField (n := n) (M := M)) → F)
    (hSep : SeparatelyTensorial q P) :
    MultilinearMap ℝ (fun _ : Fin k => TangentSpace (𝓡 n) q) F := by
  classical
  let e (v : Fin k → TangentSpace (𝓡 n) q) : Fin k → VectorField (n := n) (M := M) :=
    fun i => FiberBundle.extend (Model n) (v i)
  have he (v : Fin k → TangentSpace (𝓡 n) q) (i : Fin k) :
      MDifferentiableAt (𝓡 n) (𝓡 n).tangent
        (fun x => (⟨x, e v i x⟩ : TangentBundle (𝓡 n) M)) q :=
    FiberBundle.mdifferentiableAt_extend ..
  have hup (v : Fin k → TangentSpace (𝓡 n) q) (i : Fin k) (x : TangentSpace (𝓡 n) q) :
      e (Function.update v i x) = Function.update (e v) i (FiberBundle.extend (Model n) x) := by
    funext j
    by_cases h : j = i <;> simp [e, h]
  refine MultilinearMap.mk' (fun v => P (e v)) ?_ ?_
  · intro v i a b
    rw [hup, hup, hup]
    let E (x : TangentSpace (𝓡 n) q) := FiberBundle.extend (Model n) x
    have hAdd := (hSep (e v) (he v) i).add (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) a)
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) b)
    have hPt := (hSep (e v) (he v) i).pointwise
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) (a + b))
      (mdifferentiableAt_add_section (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) a)
        (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) b))
      (by simp [E] : E (a + b) q = (E a + E b) q)
    exact hPt.trans hAdd
  · intro v i c a
    rw [hup, hup]
    let E (x : TangentSpace (𝓡 n) q) := FiberBundle.extend (Model n) x
    have hSmul := (hSep (e v) (he v) i).smul (f := fun _ : M => c)
      mdifferentiableAt_const (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) a)
    have hPt := (hSep (e v) (he v) i).pointwise
      (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) (c • a))
      (MDifferentiableAt.smul_section mdifferentiableAt_const
        (FiberBundle.mdifferentiableAt_extend (𝓡 n) (Model n) a))
      (by simp [E] : E (c • a) q = ((fun _ : M => c) • E a) q)
    exact hPt.trans hSmul

theorem pointTensor_apply (q : M) (P : (Fin k → VectorField (n := n) (M := M)) → F)
    (hSep : SeparatelyTensorial q P) (X : Fin k → VectorField (n := n) (M := M))
    (hX : ∀ i, MDifferentiableAt (𝓡 n) (𝓡 n).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 n) M)) q) :
    pointTensor q P (fun i => X i q) = P X := by
  classical
  let Q := pointMultilinear q P hSep
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let coord (v : TangentSpace (𝓡 n) q) (j : Fin n) : ℝ := b.coord j (tangentCoordinates q v)
  have hframe (v : TangentSpace (𝓡 n) q) :
      ∑ j : Fin n, coord v j • tangentFrame q j = v := by
    apply (tangentCoordinates q).injective
    simpa [coord, b, tangentFrame, Module.Basis.coord_apply, map_sum] using b.sum_repr (tangentCoordinates q v)
  have hcalc (v : Fin k → TangentSpace (𝓡 n) q) : pointTensor q P v = Q v := by
    have hv : (fun i => ∑ j : Fin n, coord (v i) j • tangentFrame q j) = v :=
      funext (fun i => hframe (v i))
    calc
      pointTensor q P v = ∑ β : Fin k → Fin n,
          (∏ i, coord (v i) (β i)) • P (fun i => FiberBundle.extend (Model n) (tangentFrame q (β i))) := by
        simp [pointTensor, coord, b, ContinuousMultilinearMap.mkPiAlgebra_apply]
      _ = Q (fun i => ∑ j : Fin n, coord (v i) j • tangentFrame q j) := by
        rw [Q.map_sum]
        simp [Q, pointMultilinear, MultilinearMap.map_smul_univ]
      _ = Q v := by rw [hv]
  rw [hcalc]
  change P (fun i => FiberBundle.extend (Model n) (X i q)) = P X
  exact (pointwise_tuple q P hSep _ X (fun i => FiberBundle.mdifferentiableAt_extend ..)
    hX (by intro i; simp))


theorem pointTensor_full_value (q : M)
    (P : (Fin k → VectorField (n := n) (M := M)) → F)
    (hSep : SeparatelyTensorial q P) :
    ⇑(pointTensor q P) = fun v => P (fun i => FiberBundle.extend (Model n) (v i)) := by
  funext v
  simpa using (pointTensor_apply q P hSep (fun i => FiberBundle.extend (Model n) (v i))
    (fun i => FiberBundle.mdifferentiableAt_extend ..))

run_cmd Lean.logInfo "FINITE_TENSORIALITY:SOURCE_EOF_NOT_PASS"
end KnotHolonomy.ProofExecution20261113.FiniteTensoriality
