import KnotHolonomy.ProofExecution20261113.OriginalTheFourUnrotatedContractionsGiveExactlyTheNormalTarget

noncomputable section

open Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace
open KnotHolonomy.ProofExecution20261113.OriginalTheFourUnrotatedContractionsGiveExactlyTheNormalTarget
open scoped Topology Manifold ContDiff BigOperators Matrix Matrix.Norms.Elementwise

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 30000
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 900000

local notation "H" => HilbertSU2

namespace KnotHolonomy.ProofExecution20261113.OriginalFourNativeContractionsLeaveOnlyTheActualScalarHodgeLoad

universe u

section Pairs

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem pair_flip (A : V [⋀^Fin 2]→ₗ[ℝ] W) (x y : V) :
    A ![x,y] = -A ![y,x] := by
  have he : (![y,x] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![x,y] := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact A.map_swap (v := ![y,x]) (i := 0) (j := 1) (by decide)

private theorem pair_add_left (A : V [⋀^Fin 2]→ₗ[ℝ] W) (x y z : V) :
    A ![x + y,z] = A ![x,z] + A ![y,z] :=
  A.map_vecCons_add ![z] x y

private theorem pair_smul_left (A : V [⋀^Fin 2]→ₗ[ℝ] W) (r : ℝ) (x y : V) :
    A ![r • x,y] = r • A ![x,y] :=
  A.map_vecCons_smul ![y] r x

private theorem pair_add_right (A : V [⋀^Fin 2]→ₗ[ℝ] W) (x y z : V) :
    A ![x,y + z] = A ![x,y] + A ![x,z] := by
  rw [pair_flip A x (y + z), pair_add_left, pair_flip A x y, pair_flip A x z, neg_add]

private theorem pair_smul_right (A : V [⋀^Fin 2]→ₗ[ℝ] W) (r : ℝ) (x y : V) :
    A ![x,r • y] = r • A ![x,y] := by
  rw [pair_flip A x (r • y), pair_smul_left, pair_flip A x y, smul_neg]

/-- The bilinear argument of the four-contraction identity. Its first slot
is the original tangent slot, even when the basis is not orthonormal. -/
private def pairForm (I : W ≃ₗ[ℝ] H) (A : V [⋀^Fin 2]→ₗ[ℝ] W) :
    V →ₗ[ℝ] V →ₗ[ℝ] H where
  toFun x :=
    { toFun := fun y => I (A ![x,y])
      map_add' := by
        intro y z
        rw [pair_add_right, map_add]
      map_smul' := by
        intro r y
        change I (A ![x,r • y]) = r • I (A ![x,y])
        rw [pair_smul_right, map_smul] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change I (A ![x + y,z]) = I (A ![x,z]) + I (A ![y,z])
    rw [pair_add_left, map_add]
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    change I (A ![r • x,y]) = r • I (A ![x,y])
    rw [pair_smul_left, map_smul]

private theorem pairForm_flip (I : W ≃ₗ[ℝ] H) (A : V [⋀^Fin 2]→ₗ[ℝ] W) (x y : V) :
    pairForm I A x y = -pairForm I A y x := by
  change I (A ![x,y]) = -I (A ![y,x])
  rw [pair_flip A x y, map_neg]

variable [TopologicalSpace V]

/-- This only reads values. No continuity of the chosen coefficient
identification is used to transport forms. -/
private def rows (L : W →ₗ[ℝ] H) :
    (V [⋀^Fin 2]→L[ℝ] W) →ₗ[ℝ] (V → V → H) where
  toFun A x y := L (A ![x,y])
  map_add' := by
    intro A B
    funext x y
    exact map_add L (A ![x,y]) (B ![x,y])
  map_smul' := by
    intro r A
    funext x y
    exact map_smul L r (A ![x,y])

private theorem rows_difference (L : W →ₗ[ℝ] H)
    (a : ℝ) (F : V [⋀^Fin 2]→L[ℝ] W) (Y : Fin 4 → V [⋀^Fin 2]→L[ℝ] W)
    (x y : V) :
    rows L (a • F - (∑ i, Y i)) x y =
      a • rows L F x y - (∑ i, rows L (Y i) x y) := by
  rw [map_sub, map_smul, map_sum]
  simp only [Pi.sub_apply, Pi.smul_apply, Finset.sum_apply]

private theorem rows_injective (I : W ≃ₗ[ℝ] H) :
    Function.Injective (rows (V := V) I.toLinearMap) := by
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro t
  have ht : ![t 0,t 1] = t := by
    funext i
    fin_cases i <;> rfl
  have he : I (A ![t 0,t 1]) = I (B ![t 0,t 1]) :=
    congrFun (congrFun h (t 0)) (t 1)
  rw [ht] at he
  exact I.injective he

private def rotate (j : H) : H →ₗ[ℝ] H :=
  -((1 / 2 : ℝ) • (adjoint (toActual j)).toLinearMap)

private theorem scalar_load (φ a : ℝ) (hφ : φ ≠ 0) (b c : H)
    (hc : c = -(φ * a) • b) :
    a • b = φ⁻¹ • (-c) := by
  rw [hc, neg_smul, neg_neg, smul_smul, inv_mul_cancel_left₀ hφ]

/-- First sum the four physical brackets. Only the weight is inverted,
so the argument includes the zero set of either cutoff. -/
private theorem before_projection (I : W ≃ₗ[ℝ] H) (E : Module.Basis (Fin 4) ℝ V)
    (j : W) (hj : toMatrix (I j) * toMatrix (I j) = -1)
    (η ξ φ : ℝ) (hφ : φ ≠ 0)
    (F : V [⋀^Fin 2]→L[ℝ] W) (γ : V [⋀^Fin 2]→L[ℝ] ℝ)
    (R : Fin 4 → V [⋀^Fin 2]→L[ℝ] W) :
    let a := η ^ 2 * ξ
    let C := fun (b c : H) => adjoint (toActual b) c
    let K := fun b : H => (1 / 2 : ℝ) • C (I j) b
    let Q := fun b : H => -K (K b)
    let p := fun (i : Fin 4) (v : V) => (η * E.repr v i) • I j
    let z := fun (i : Fin 4) (v : V) => (η * ξ / (4 * φ)) • I (F ![E i,v])
    (∀ i x y, I (R i ![x,y]) = φ • (C (p i x) (z i y) - C (p i y) (z i x))) →
    (∀ x y, γ ![x,y] • I j = -(φ * a) • (I (F ![x,y]) - Q (I (F ![x,y])))) →
    a • rows I.toLinearMap F -
        (∑ i, rows ((rotate (I j)).comp I.toLinearMap) (R i)) =
      φ⁻¹ • (-(rows I.toLinearMap (γ.smulRight j))) := by
  intro a C K Q p z hR hγ
  have hfour := (the_four_unrotated_contractions_give_exactly_the_normal_target
    (I j) hj).2 V E (pairForm I F.toAlternatingMap)
      (pairForm_flip I F.toAlternatingMap) η ξ φ hφ
  funext x y
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Finset.sum_apply]
  change a • I (F ![x,y]) - (∑ i, -K (I (R i ![x,y]))) =
    φ⁻¹ • (-I ((γ.smulRight j) ![x,y]))
  rw [ContinuousAlternatingMap.smulRight_apply, map_smul]
  simp only [hR]
  exact (hfour x y).2.2.trans (scalar_load φ a hφ _ _ (hγ x y))

end Pairs

section Projection

variable {Knot : Representative} {disk : ImmersedDisk Knot} (G : Completion.Geometry disk)
  (g : ASDGeometry.Metric G) (q : ASDGeometry.Complement G)

private def atPair {V : Type} (x y : V) : (V → V → H) →ₗ[ℝ] H where
  toFun f := f x y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Raise the two indices on coefficient rows using the inverse of the
actual metric Gram matrix. No property of the contraction basis enters. -/
private def raiseRows (i j : Fin 4) :
    (TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → H) →ₗ[ℝ] H :=
  ∑ k : Fin 4, ∑ l : Fin 4,
    (((ASDGeometry.metricGram G g q)⁻¹ i k) * ((ASDGeometry.metricGram G g q)⁻¹ j l)) •
      atPair (ASDGeometry.tangentFrame G q k) (ASDGeometry.tangentFrame G q l)

/-- The orientation, volume and complementary pair come from hodgeAt. -/
private def starRows (x y : TangentSpace (𝓡 4) q) :
    (TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → H) →ₗ[ℝ] H :=
  ∑ k : Fin 6, (ASDGeometry.twoFormBasis G q k ![x,y]) •
      (ASDGeometry.volumeCoefficient G g q • raiseRows G g q
        (ASDGeometry.pairFirst (ASDGeometry.complementaryPair k))
        (ASDGeometry.pairSecond (ASDGeometry.complementaryPair k)))

private def project (x y : TangentSpace (𝓡 4) q) :
    (TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → H) →ₗ[ℝ] H :=
  (1 / 2 : ℝ) • (atPair x y + starRows G g q x y)

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem atPair_rows {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (L : W →ₗ[ℝ] H) (A : V [⋀^Fin 2]→L[ℝ] W) (x y : V) :
    atPair x y (rows L A) = L (A ![x,y]) := rfl

private theorem raised_rows_apply (L : W →ₗ[ℝ] H)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W) (i j : Fin 4) :
    raiseRows G g q i j (rows L A) = L (ASDGeometry.raisedCoefficient G g q A i j) := by
  simp only [raiseRows, LinearMap.sum_apply, LinearMap.smul_apply,
    ASDGeometry.raisedCoefficient, map_sum, map_smul, atPair_rows]

private theorem star_rows_apply (L : W →ₗ[ℝ] H)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (x y : TangentSpace (𝓡 4) q) :
    starRows G g q x y (rows L A) = L (ASDGeometry.hodgeAt G g q A ![x,y]) := by
  simp only [starRows, LinearMap.sum_apply, LinearMap.smul_apply,
    raised_rows_apply, ASDGeometry.hodgeAt, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smulRight_apply, map_sum, map_smul]

/-- Use this twice, for the original coefficient readout and for its
composition with the negative rotation. Both have the same scalar kernel. -/
private theorem project_rows (L : W →ₗ[ℝ] H)
    (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (x y : TangentSpace (𝓡 4) q) :
    project G g q x y (rows L A) =
      rows L ((1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A)) x y := by
  change project G g q x y (rows L A) =
    L (((1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A)) ![x,y])
  simp only [project, LinearMap.smul_apply, LinearMap.add_apply,
    atPair_rows, star_rows_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.add_apply, map_add, map_smul]

private theorem project_difference (x y : TangentSpace (𝓡 4) q)
    (a b : ℝ) (f t : TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → H)
    (r : Fin 4 → TangentSpace (𝓡 4) q → TangentSpace (𝓡 4) q → H)
    (he : a • f - (∑ i, r i) = b • (-t)) :
    a • project G g q x y f - (∑ i, project G g q x y (r i)) =
      b • (-project G g q x y t) := by
  have h := congrArg (project G g q x y) he
  rw [map_sub, map_smul, map_sum, map_smul, map_neg] at h
  exact h

/-- Pass the single unprojected equality through the same linear
combination on both sides. The projected brackets are read back using
their physical representatives Y, without any assumptions on sd². -/
private theorem after_projection (I : W ≃ₗ[ℝ] H) (D : W →ₗ[ℝ] H)
    (a b : ℝ) (F U : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
    (R Y : Fin 4 → TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W) :
    let sd := fun A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W =>
      (1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A)
    sd F = F →
    (∀ i x y, I (Y i ![x,y]) = D (sd (R i) ![x,y])) →
    a • rows I.toLinearMap F - (∑ i, rows D (R i)) =
      b • (-(rows I.toLinearMap U)) →
    a • F - (∑ i, Y i) = b • (-(sd U)) := by
  intro sd hF hY h
  have read (L : W →ₗ[ℝ] H) (A : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] W)
      (x y : TangentSpace (𝓡 4) q) :
      project G g q x y (rows L A) = rows L (sd A) x y :=
    project_rows G g q L A x y
  have rot (i : Fin 4) (x y : TangentSpace (𝓡 4) q) :
      rows D (sd (R i)) x y = rows I.toLinearMap (Y i) x y := (hY i x y).symm
  apply rows_injective I
  funext x y
  rw [rows_difference, map_smul, map_neg]
  have he := project_difference G g q x y a b
    (rows I.toLinearMap F) (rows I.toLinearMap U) (fun i => rows D (R i)) h
  simp only [read, hF, rot] at he
  exact he

end Projection

/-- Four native contractions give the weighted scalar load in the same
self-dual fiber. The tangent basis can be arbitrary and the coefficient
identification is only required to be a real linear equivalence. -/
theorem four_native_contractions_leave_only_the_actual_scalar_hodge_load :
    ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      ∀ q : P,
      let V := TangentSpace (𝓡 4) q
      let W := ASDAdjoint.Fiber S.bundle q
      ∀ (I : W ≃ₗ[ℝ] H) (E : Module.Basis (Fin 4) ℝ V) (j : W),
      let j₀ := I j
      toMatrix j₀ * toMatrix j₀ = -1 →
      ∀ η ξ φ : ℝ, φ ≠ 0 →
      let a := η ^ 2 * ξ
      ∀ (F : V [⋀^Fin 2]→L[ℝ] W) (γ : V [⋀^Fin 2]→L[ℝ] ℝ)
        (R Y : Fin 4 → V [⋀^Fin 2]→L[ℝ] W),
      let sd := fun A : V [⋀^Fin 2]→L[ℝ] W =>
        (1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A)
      sd F = F →
      let C := fun (b c : H) => adjoint (toActual b) c
      let K := fun b : H => (1 / 2 : ℝ) • C j₀ b
      let Q := fun b : H => -K (K b)
      let p := fun (i : Fin 4) (v : V) => (η * E.repr v i) • j₀
      let z := fun (i : Fin 4) (v : V) => (η * ξ / (4 * φ)) • I (F ![E i,v])
      (∀ i x y, I (R i ![x,y]) = φ • (C (p i x) (z i y) - C (p i y) (z i x))) →
      (∀ i x y, I (Y i ![x,y]) = -K (I (sd (R i) ![x,y]))) →
      (∀ x y, γ ![x,y] • j₀ = -(φ * a) • (I (F ![x,y]) - Q (I (F ![x,y])))) →
      a • F - (∑ i, Y i) = φ⁻¹ • (-(sd (γ.smulRight j))) := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P
  let _ := S.adjoint.fiberBundle
  let _ := S.adjoint.vectorBundle
  let _ := S.adjoint.smoothBundle
  intro g q V W I E j j₀ hj η ξ φ hφ a F γ R Y sd hF C K Q p z hR hY hγ
  have h := before_projection I E j hj η ξ φ hφ F γ R hR hγ
  exact after_projection G g q I ((rotate j₀).comp I.toLinearMap)
    a φ⁻¹ F (γ.smulRight j) R Y hF hY h

private theorem checkedExpected :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
      (S : ASDSetup.Raw.{u} disk ν omega),
      let G := S.completion
      letI := G.ambientT2
      letI := G.ambientCharts
      letI := G.ambientManifold
      let P := ASDGeometry.Complement G
      letI := S.adjoint.fiberBundle
      letI := S.adjoint.vectorBundle
      letI := S.adjoint.smoothBundle
      let g := S.metricData.metric
      ∀ q : P,
      let V := TangentSpace (𝓡 4) q
      let W := ASDAdjoint.Fiber S.bundle q
      ∀ (I : W ≃ₗ[ℝ] H) (E : Module.Basis (Fin 4) ℝ V) (j : W),
      let j₀ := I j
      toMatrix j₀ * toMatrix j₀ = -1 →
      ∀ η ξ φ : ℝ, φ ≠ 0 →
      let a := η ^ 2 * ξ
      ∀ (F : V [⋀^Fin 2]→L[ℝ] W) (γ : V [⋀^Fin 2]→L[ℝ] ℝ)
        (R Y : Fin 4 → V [⋀^Fin 2]→L[ℝ] W),
      let sd := fun A : V [⋀^Fin 2]→L[ℝ] W =>
        (1 / 2 : ℝ) • (A + ASDGeometry.hodgeAt G g q A)
      sd F = F →
      let C := fun (b c : H) => adjoint (toActual b) c
      let K := fun b : H => (1 / 2 : ℝ) • C j₀ b
      let Q := fun b : H => -K (K b)
      let p := fun (i : Fin 4) (v : V) => (η * E.repr v i) • j₀
      let z := fun (i : Fin 4) (v : V) => (η * ξ / (4 * φ)) • I (F ![E i,v])
      (∀ i x y, I (R i ![x,y]) = φ • (C (p i x) (z i y) - C (p i y) (z i x))) →
      (∀ i x y, I (Y i ![x,y]) = -K (I (sd (R i) ![x,y]))) →
      (∀ x y, γ ![x,y] • j₀ = -(φ * a) • (I (F ![x,y]) - Q (I (F ![x,y])))) →
      a • F - (∑ i, Y i) = φ⁻¹ • (-(sd (γ.smulRight j))) := four_native_contractions_leave_only_the_actual_scalar_hodge_load.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFourNativeContractionsLeaveOnlyTheActualScalarHodgeLoad
