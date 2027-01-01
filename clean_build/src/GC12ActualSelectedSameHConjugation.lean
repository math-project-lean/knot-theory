import GC12ActualSelectedIntersectionCarrier

noncomputable section
set_option autoImplicit false

open Set
open scoped Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12

open GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Conjugate the already selected H by the canonical carrier homeomorphism.
No new homotopy or point of the face is selected. -/
def actualSelectedIntersectionConjugateH
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ ↑a)
    (b : ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)))
    (H : (ContinuousMap.id ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true))).Homotopy
      (ContinuousMap.const ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)) b)) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
    let Ja : Set (↥a) := {i | i.val ∈ J}
    let V := ⋂ i ∈ Ja, Q i
    let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
    (ContinuousMap.id ↥V).Homotopy (ContinuousMap.const ↥V (e b)) := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let V := ⋂ i ∈ Ja, Q i
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  change (ContinuousMap.id ↥V).Homotopy (ContinuousMap.const ↥V (e b))
  refine
    { toFun := fun q => e (H (q.1,e.symm q.2))
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · exact e.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
  · intro y
    calc
      e (H (0,e.symm y)) = e (e.symm y) := congrArg e (H.map_zero_left (e.symm y))
      _ = y := e.apply_symm_apply y
  · intro y
    exact congrArg e (H.map_one_left (e.symm y))

/-- The conjugated H is literally the original H under transport and
preserves the original face, with endpoint the image of the same b. -/
theorem actualSelectedIntersectionConjugateH_sameWitness
    (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (S : range (inclusion (actualBoundary x d n hn) true) → Set (ActualAuxiliaryDouble x d n hn))
    (a : Finset (range (inclusion (actualBoundary x d n hn) true)))
    (J : Set (range (inclusion (actualBoundary x d n hn) true))) (hJa : J ⊆ ↑a)
    (b : ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)))
    (H : (ContinuousMap.id ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true))).Homotopy
      (ContinuousMap.const ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)) b))
    (hb : b.val ∈ range (inclusion (actualBoundary x d n hn) true) \
      range (actualInteriorInclusion x d n hn))
    (hH : ∀ q : unitInterval × ↥((⋂ p ∈ J, S p) ∩ range (inclusion (actualBoundary x d n hn) true)),
      q.2.val ∈ range (inclusion (actualBoundary x d n hn) true) \
        range (actualInteriorInclusion x d n hn) →
      (H q).val ∈ range (inclusion (actualBoundary x d n hn) true) \
        range (actualInteriorInclusion x d n hn)) :
    let F := range (inclusion (actualBoundary x d n hn) true)
    let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
    let Ja : Set (↥a) := {i | i.val ∈ J}
    let V := ⋂ i ∈ Ja, Q i
    let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
    let U := range (actualInteriorInclusion x d n hn)
    let K := actualSelectedIntersectionConjugateH x d n hn S a J hJa b H
    (e b).val.val ∈ F \ U ∧
      (∀ q : unitInterval × ↥V, K q = e (H (q.1,e.symm q.2))) ∧
      ∀ q : unitInterval × ↥V,
        q.2.val.val ∈ F \ U → (K q).val.val ∈ F \ U := by
  let F := range (inclusion (actualBoundary x d n hn) true)
  let Q : ↥a → Set F := fun i => Subtype.val ⁻¹' S i.val
  let Ja : Set (↥a) := {i | i.val ∈ J}
  let V := ⋂ i ∈ Ja, Q i
  let e := actualSelectedIntersectionCarrierHomeomorph x d n hn S a J hJa
  let U := range (actualInteriorInclusion x d n hn)
  let K := actualSelectedIntersectionConjugateH x d n hn S a J hJa b H
  change (e b).val.val ∈ F \ U ∧
    (∀ q : unitInterval × ↥V, K q = e (H (q.1,e.symm q.2))) ∧
    ∀ q : unitInterval × ↥V, q.2.val.val ∈ F \ U → (K q).val.val ∈ F \ U
  refine ⟨(actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa b).2.mpr hb,
    fun _ => rfl,?_⟩
  intro q hq
  have hy : (e (e.symm q.2)).val.val ∈ F \ U := by
    rw [e.apply_symm_apply]
    exact hq
  have hx : (e.symm q.2).val ∈ F \ U :=
    (actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa (e.symm q.2)).2.mp hy
  change (e (H (q.1,e.symm q.2))).val.val ∈ F \ U
  exact (actualSelectedIntersectionCarrier_overAmbient x d n hn S a J hJa
    (H (q.1,e.symm q.2))).2.mpr (hH (q.1,e.symm q.2) hx)

#print axioms actualSelectedIntersectionConjugateH
#print axioms actualSelectedIntersectionConjugateH_sameWitness

end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC12
