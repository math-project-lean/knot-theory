import PatchTransfer036
import SurfacePartition036

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open MeasureTheory

namespace Knot036.Chart

theorem subtype_transfer {V : Set Axis2} (hV : MeasurableSet V) (U : Set V)
    (hU : MeasurableSet U) (f : V → Axis2) (D : V → Axis2 →L[ℝ] Axis2)
    (g : Axis2 → ℝ) (w : V → ℝ)
    (hd : ∀ p ∈ U, ∀ F : Axis2 → Axis2, (∀ q : V, F q.val = f q) →
      HasFDerivWithinAt F (D p) V p.val)
    (hinj : Set.InjOn f U) (hg : Integrable g volume)
    (he : ∀ p ∈ U, |(D p).det| * g (f p) = w p) (hz : ∀ p, p ∉ U → w p = 0) :
    MeasurableSet (f '' U) ∧ Integrable w (Measure.comap Subtype.val volume) ∧
      (∫ u in f '' U, g u) = ∫ x, w x ∂Measure.comap Subtype.val volume := by
  classical
  let e : V → Axis2 := Subtype.val
  let A : Set Axis2 := e '' U
  let F (x : Axis2) : Axis2 := if hx : x ∈ V then f ⟨x,hx⟩ else 0
  let D' (x : Axis2) : Axis2 →L[ℝ] Axis2 := if hx : x ∈ V then D ⟨x,hx⟩ else 0
  let W (x : Axis2) : ℝ := if hx : x ∈ V then w ⟨x,hx⟩ else 0
  have hemb : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hV
  have hA : MeasurableSet A := hemb.measurableSet_image.mpr hU
  have hSub : A ⊆ V := by
    rintro _ ⟨p,_,rfl⟩
    exact p.property
  have hF (p : V) : F p.val = f p := by simp only [F, dif_pos p.property]
  have hD (p : V) : D' p.val = D p := by simp only [D', dif_pos p.property]
  have hW (p : V) : W p.val = w p := by simp only [W, dif_pos p.property]
  have hDeriv : ∀ x ∈ A, HasFDerivWithinAt F (D' x) A x := by
    rintro _ ⟨p,hp,rfl⟩
    change HasFDerivWithinAt F (D' p.val) A p.val
    rw [hD]
    exact (hd p hp F hF).mono hSub
  have hInj : InjOn F A := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hpq
    exact congrArg e (hinj hp hq ((hF p).symm.trans (hpq.trans (hF q))))
  have hValue : ∀ x ∈ A, |(D' x).det| * g (F x) = W x := by
    rintro _ ⟨p,hp,rfl⟩
    change |(D' p.val).det| * g (F p.val) = W p.val
    simpa only [hD p, hF p, hW p] using he p hp
  have hZero : ∀ x ∈ V, x ∉ A → W x = 0 := by
    intro x hx hNot
    let p : V := ⟨x,hx⟩
    have hp : p ∉ U := fun h => hNot ⟨p,h,rfl⟩
    exact (hW p).trans (hz p hp)
  have hImage : F '' A = f '' U := by
    ext y
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,hEq⟩
      exact ⟨p,hp,(hF p).symm.trans hEq⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨e p,⟨p,hp,rfl⟩,hF p⟩
  obtain ⟨hMeas, hInt, hIntegral⟩ := patch_transfer hV hA hSub hDeriv hInj hg hValue hZero
  obtain ⟨hIntSubtype, hIntegralSubtype⟩ :=
    interior_integral hV hV Subset.rfl (by simp) w W (fun p _ => (hW p).symm) hInt
  rw [hImage] at hMeas hIntegral
  exact ⟨hMeas, hIntSubtype, hIntegral.trans hIntegralSubtype.symm⟩

#print axioms subtype_transfer

end Knot036.Chart
