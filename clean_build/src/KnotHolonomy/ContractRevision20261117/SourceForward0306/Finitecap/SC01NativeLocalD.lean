import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC01NativeCarrier
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
variable (I : ModelWithCorners ℝ E H)

def chartPush (p y : M) : TangentSpace I y →L[ℝ] E :=
  let e := extChartAt I p
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e y)).toContinuousLinearMap ∘SL mfderiv I 𝓘(ℝ,E) e y

def localDAt (k : ℕ) (a : PointForms (M := M) I k) (p y : M) :
    TangentSpace I y [⋀^Fin (k+1)]→L[ℝ] ℂ :=
  let e := extChartAt I p
  (extDerivWithin (nativeCoordinate I k a p) e.target (e y)).compContinuousLinearMap
    (chartPush I p y)

def nativeRawD (k : ℕ) (a : PointForms (M := M) I k) : PointForms (M := M) I (k+1) :=
  fun p => localDAt I k a p p

lemma nativeCoordinate_localD_at (k : ℕ) (a : PointForms (M := M) I k) [IsManifold I 1 M]
    (p : M) (z : E) (hz : z ∈ (extChartAt I p).target) :
    (localDAt I k a p ((extChartAt I p).symm z)).compContinuousLinearMap
      (mfderivWithin 𝓘(ℝ,E) I (extChartAt I p).symm (range I) z ∘SL
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) =
      extDerivWithin (nativeCoordinate I k a p) (extChartAt I p).target z := by
  let e := extChartAt I p
  have he : e (e.symm z) = z := e.right_inv hz
  have hm := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := I) (x := p) hz
  unfold localDAt chartPush
  change ((extDerivWithin (nativeCoordinate I k a p) e.target (e (e.symm z))).compContinuousLinearMap
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (e.symm z))).toContinuousLinearMap ∘SL
      mfderiv I 𝓘(ℝ,E) e (e.symm z))).compContinuousLinearMap _ = _
  have hv (v : E) :
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (e.symm z)))
        (mfderiv I 𝓘(ℝ,E) e (e.symm z)
          (mfderivWithin 𝓘(ℝ,E) I e.symm (range I) z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v))) = v := by
    have hv' := congrArg (fun l : E →L[ℝ] E =>
      l ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) hm
    have hid : mfderiv I 𝓘(ℝ,E) e (e.symm z)
          (mfderivWithin 𝓘(ℝ,E) I e.symm (range I) z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v)) =
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) := hv'
    rw [hid]
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (e.symm z)))
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm v) = v
    rw [he, ContinuousLinearEquiv.apply_symm_apply]
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hfun : (fun i : Fin (k+1) =>
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e (e.symm z)))
        (mfderiv I 𝓘(ℝ,E) e (e.symm z)
          (mfderivWithin 𝓘(ℝ,E) I e.symm (range I) z
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (v i))))) = v :=
    funext (fun i => hv (v i))
  change extDerivWithin (nativeCoordinate I k a p) e.target (e (e.symm z)) (fun i => _) = _
  exact (congrArg (fun w => extDerivWithin (nativeCoordinate I k a p) e.target (e (e.symm z)) w)
    hfun).trans (congrArg (fun w => extDerivWithin (nativeCoordinate I k a p) e.target w v) he)

#print axioms nativeCoordinate_localD_at
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC01
