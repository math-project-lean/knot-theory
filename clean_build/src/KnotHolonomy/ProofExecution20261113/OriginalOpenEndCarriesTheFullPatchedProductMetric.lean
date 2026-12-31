import KnotHolonomy.ProofExecution20261113.OriginalOpenEndsHaveGlobalSmoothInverseCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalOpenEndInverseSplitsIntoSmoothComplementAndTime

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 19000
set_option synthInstance.maxHeartbeats 1240000

open Set Function Filter Bundle Manifold Topology
open scoped Topology ContDiff Manifold InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open ASDGeometry

namespace KnotHolonomy.ProofExecution20261113.OriginalOpenEndCarriesTheFullPatchedProductMetric

-- Bundle the already patched metric itself. No coordinate frame or new
-- topology is chosen for the knot complement. The model identifies the
-- domain of a linear map at a fixed point only.
set_option maxHeartbeats 900000 in
private def conePair (k : Representative) (ν : ℝ)
    (x : KnotHolonomy.Family.KnotComplement.Complement k) :
    Model 3 →L[ℝ] Model 3 →L[ℝ] ℝ := by
  let a : Model 3 → Model 3 → ℝ := patchedConeInner k ν x
  have sym (v w : Model 3) : a v w = a w v := patchedConeInner_symmetric k ν x v w
  have addL (u v w : Model 3) : a (u + v) w = a u w + a v w :=
    patchedConeInner_add_left k ν x u v w
  have smulL (c : ℝ) (u v : Model 3) : a (c • u) v = c • a u v :=
    patchedConeInner_smul_left k ν c x u v
  have addR (u v w : Model 3) : a u (v + w) = a u v + a u w := by
    rw [sym u (v + w), addL, sym v u, sym w u]
  have smulR (c : ℝ) (u v : Model 3) : a u (c • v) = c • a u v := by
    rw [sym u (c • v), smulL, sym v u]
  let b := LinearMap.mk₂ ℝ a addL smulL addR smulR
  exact (LinearMap.toContinuousLinearMap.toLinearMap.comp b).toContinuousLinearMap

private theorem conePair_apply (k : Representative) (ν : ℝ)
    (x : KnotHolonomy.Family.KnotComplement.Complement k)
    (v w : TangentSpace (𝓡 3) x) :
    conePair k ν x v w = patchedConeInner k ν x v w := rfl

-- Positivity for a pure time vector requires the zero value of the
-- spatial quadratic form, not the strict spatial inequality.
private theorem coneZero (k : Representative) (ν : ℝ)
    (x : KnotHolonomy.Family.KnotComplement.Complement k) :
    patchedConeInner k ν x 0 0 = 0 := by
  rw [← conePair_apply]
  exact map_zero (conePair k ν x 0)

private theorem productPositive (k : Representative) {ν : ℝ} (hν : ν ≠ 0)
    (x : KnotHolonomy.Family.KnotComplement.Complement k)
    (v : TangentSpace (𝓡 3) x) (t : ℝ) (hn : v = 0 → t ≠ 0) :
    0 < t * t + patchedConeInner k ν x v v := by
  by_cases hv : v = 0
  · have ht := hn hv
    rw [hv, coneZero, add_zero]
    exact mul_self_pos.mpr ht
  · exact add_pos_of_nonneg_of_pos (mul_self_nonneg t)
      (patchedConeInner_self_pos k hν x v hv)

-- Equality of base points is needed here. Equality of the two pairs
-- of vectors as model vectors alone would be insufficient.
private theorem transportPair (k : Representative) (ν : ℝ)
    (x y : KnotHolonomy.Family.KnotComplement.Complement k) (h : x = y)
    (v w : TangentSpace (𝓡 3) x) (v' w' : TangentSpace (𝓡 3) y)
    (hv : (v : Model 3) = v') (hw : (w : Model 3) = w') :
    patchedConeInner k ν x v w = patchedConeInner k ν y v' w' := by
  subst y
  exact congrArg₂ (patchedConeInner k ν x) hv hw

section Pullback

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Model 4) P]

-- Keep the two differentials separate: the range of the first is
-- a tangent to the actual knot complement, the second is a scalar.
set_option maxHeartbeats 900000 in
private def productTensor (k : Representative) (ν : ℝ)
    (f : P → KnotHolonomy.Family.KnotComplement.Complement k) (u : P → ℝ) (q : P) :
    TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ := by
  let S : Model 4 →L[ℝ] Model 3 := mfderiv (𝓡 4) (𝓡 3) f q
  let T : Model 4 →L[ℝ] ℝ := mvfderiv (𝓡 4) u q
  let A : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp T T
  let B : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ := (conePair k ν (f q)).bilinearComp S S
  exact A + B

variable (k : Representative) (ν : ℝ)
variable (f : P → KnotHolonomy.Family.KnotComplement.Complement k) (u : P → ℝ)

set_option maxHeartbeats 900000 in
private theorem productTensor_apply (q : P) (v w : TangentSpace (𝓡 4) q) :
    productTensor k ν f u q v w =
      mvfderiv (𝓡 4) u q v * mvfderiv (𝓡 4) u q w +
      patchedConeInner k ν (f q) (mfderiv (𝓡 4) (𝓡 3) f q v)
        (mfderiv (𝓡 4) (𝓡 3) f q w) := by
  rw [← conePair_apply]
  rfl

private theorem productSymmetric (q : P) (v w : TangentSpace (𝓡 4) q) :
    productTensor k ν f u q v w = productTensor k ν f u q w v := by
  rw [productTensor_apply, productTensor_apply]
  exact congrArg₂ (· + ·) (mul_comm _ _) (patchedConeInner_symmetric k ν (f q) _ _)

-- Evaluate the tensor at a pair of prescribed velocities using the
-- actual base point and the derivatives in both slots.
set_option maxHeartbeats 900000 in
private theorem evaluateProduct (q : P)
    (x : KnotHolonomy.Family.KnotComplement.Complement k) (hx : f q = x)
    (v w : TangentSpace (𝓡 4) q) (v' w' : TangentSpace (𝓡 3) x)
    (t s : ℝ)
    (hv : (mfderiv (𝓡 4) (𝓡 3) f q v : Model 3) = v')
    (hw : (mfderiv (𝓡 4) (𝓡 3) f q w : Model 3) = w')
    (ht : (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u q v : ℝ) = t)
    (hs : (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u q w : ℝ) = s) :
    productTensor k ν f u q v w = t * s + patchedConeInner k ν x v' w' := by
  have ht' : mvfderiv (𝓡 4) u q v = t := ht
  have hs' : mvfderiv (𝓡 4) u q w = s := hs
  rw [productTensor_apply, ht', hs']
  exact congrArg (t * s + ·) (transportPair k ν (f q) x hx
    (mfderiv (𝓡 4) (𝓡 3) f q v) (mfderiv (𝓡 4) (𝓡 3) f q w) v' w' hv hw)

variable [IsManifold (𝓡 4) ∞ P]

-- The tangent map theorem gives a within derivative. Openness of V
-- lets us use the unrestricted derivative without changing the function
-- on the part of the tangent bundle used by the metric contract.
set_option maxHeartbeats 900000 in
private theorem coneQuadratic {V : Set P} (ho : IsOpen V)
    (hf : ContMDiffOn (𝓡 4) (𝓡 3) ∞ f V) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) P =>
        patchedConeInner k ν (f z.proj)
          (mfderiv (𝓡 4) (𝓡 3) f z.proj z.2)
          (mfderiv (𝓡 4) (𝓡 3) f z.proj z.2))
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V) := by
  have ht := hf.contMDiffOn_tangentMapWithin
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) ho.uniqueMDiffOn
  have hc := patchedConeInner_quadratic_contMDiff k ν
  apply (hc.comp_contMDiffOn ht).congr
  intro z hz
  change patchedConeInner k ν (f z.proj)
      (mfderiv (𝓡 4) (𝓡 3) f z.proj z.2)
      (mfderiv (𝓡 4) (𝓡 3) f z.proj z.2) =
    patchedConeInner k ν (f z.proj)
      (mfderivWithin (𝓡 4) (𝓡 3) f V z.proj z.2)
      (mfderivWithin (𝓡 4) (𝓡 3) f V z.proj z.2)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hz)]

set_option maxHeartbeats 900000 in
private theorem timeVelocity {V : Set P} (ho : IsOpen V)
    (hu : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ u V) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) P => mvfderiv (𝓡 4) u z.proj z.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V) := by
  have ht := hu.contMDiffOn_tangentMapWithin
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞) ho.uniqueMDiffOn
  have hv := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ) (n := ∞)
  apply (hv.comp_contMDiffOn ht).congr
  intro z hz
  change (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u z.proj))
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u z.proj z.2) =
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u z.proj))
      (mfderivWithin (𝓡 4) 𝓘(ℝ, ℝ) u V z.proj z.2)
  rw [mfderivWithin_of_mem_nhds (ho.mem_nhds hz)]

set_option maxHeartbeats 900000 in
private theorem productQuadratic {V : Set P} (ho : IsOpen V)
    (hf : ContMDiffOn (𝓡 4) (𝓡 3) ∞ f V)
    (hu : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℝ) ∞ u V) :
    ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
      (fun z : TangentBundle (𝓡 4) P => productTensor k ν f u z.proj z.2 z.2)
      ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V) := by
  have hc := coneQuadratic k ν f ho hf
  have ht := timeVelocity u ho hu
  apply ((ht.mul ht).add hc).congr
  intro z _
  exact productTensor_apply k ν f u z.proj z.2 z.2

end Pullback

variable {K : Representative} {d : ImmersedDisk K}

-- The recipe is evaluated before restricting the open end by any
-- time threshold. This also covers points on a later overlap with a
-- normal chart of the surface.
private def endRecipe (G : Completion.Geometry d) (e : Bool) (ν : ℕ)
    (B : ∀ q : ASDGeometry.Complement G,
      TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ) : Prop :=
  ∀ (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (v w : TangentSpace Completion.ambientEndModel p),
    B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
      v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
        (endBoundaryPoint G e p hp)
        (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)

-- Supply the formula with the lifted derivative at exactly the same
-- base point used to define the metric on the knot complement.
set_option maxHeartbeats 900000 in
private theorem pullbackRecipe (G : Completion.Geometry d) (e : Bool) (ν : ℕ)
    (f : ASDGeometry.Complement G →
      KnotHolonomy.Family.KnotComplement.Complement (endKnot (K := K) e))
    (u : ASDGeometry.Complement G → ℝ)
    (hx : ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)),
      f (endPoint G e p hp) = endBoundaryPoint G e p hp)
    (hd : ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (v : TangentSpace Completion.ambientEndModel p),
      (mfderiv (𝓡 4) (𝓡 3) f (endPoint G e p hp)
        (endVector G e p hp v) : Model 3) = endSpatialVector G e p hp v ∧
      (mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u (endPoint G e p hp)
        (endVector G e p hp v) : ℝ) = v.2) :
    endRecipe G e ν (productTensor (endKnot (K := K) e) (ν : ℝ) f u) := by
  intro p hp v w
  obtain ⟨hv, ht⟩ := hd p hp v
  obtain ⟨hw, hs⟩ := hd p hp w
  exact evaluateProduct (endKnot (K := K) e) (ν : ℝ) f u
    (endPoint G e p hp) (endBoundaryPoint G e p hp) (hx p hp)
    (endVector G e p hp v) (endVector G e p hp w)
    (endSpatialVector G e p hp v) (endSpatialVector G e p hp w)
    v.2 w.2 hv hw ht hs

private theorem endVector_zero (G : Completion.Geometry d) (e : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d)) :
    endVector G e p hp 0 = 0 := by
  let := G.ambientCharts
  let := G.ambientManifold
  change inclusionDerivativeInverse G (endPoint G e p hp)
    (mfderiv Completion.ambientEndModel (𝓡 4) (openEndMap (d := d) e) p 0) = 0
  rw [map_zero, map_zero]

-- Use surjectivity in the actual complement tangent space. In particular
-- the positivity statement is not restricted to a preselected frame.
set_option maxHeartbeats 900000 in
private theorem positiveAtEndPoint (G : Completion.Geometry d) (e : Bool)
    (ν : ℕ) (hν : 0 < ν)
    (B : ∀ q : ASDGeometry.Complement G,
      TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (hB : endRecipe G e ν B)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
    (hs : Surjective (endVector G e p hp))
    (hker : ∀ v : TangentSpace Completion.ambientEndModel p,
      endSpatialVector G e p hp v = 0 → v.2 = 0 → v = 0) :
    ∀ w : TangentSpace (𝓡 4) (endPoint G e p hp), w ≠ 0 →
      0 < B (endPoint G e p hp) w w := by
  intro w hw
  obtain ⟨v, rfl⟩ := hs w
  have hv : v ≠ 0 := by
    intro hz
    exact hw ((congrArg (endVector G e p hp) hz).trans (endVector_zero G e p hp))
  have hν' : (ν : ℝ) ≠ 0 := by exact_mod_cast hν.ne'
  rw [hB p hp v v]
  exact productPositive (endKnot (K := K) e) hν'
    (endBoundaryPoint G e p hp) (endSpatialVector G e p hp v) v.2
    (fun hspace htime => hv (hker v hspace htime))

-- The complement remembers that the ambient point avoids the surface.
-- Transport that proof first, then use subtype extensionality to move
-- the entire positivity statement, including its dependent tangent type.
set_option maxHeartbeats 900000 in
private theorem positiveOnImage (G : Completion.Geometry d) (e : Bool)
    (B : ∀ q : ASDGeometry.Complement G,
      TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (hpos : ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d))
        (w : TangentSpace (𝓡 4) (endPoint G e p hp)), w ≠ 0 →
        0 < B (endPoint G e p hp) w w) :
    ∀ q : ASDGeometry.Complement G, q.val ∈ range (openEndMap (d := d) e) →
      ∀ w : TangentSpace (𝓡 4) q, w ≠ 0 → 0 < B q w w := by
  intro q hq
  obtain ⟨p, he⟩ := hq
  have hp : openEndMap (d := d) e p ∉ range (Completion.surfaceMap d) := by
    rw [he]
    exact q.property
  have hx : endPoint G e p hp = q := Subtype.ext he
  exact hx ▸ hpos p hp

set_option maxHeartbeats 900000 in
theorem openEndProductMetric :
    ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (ν : ℕ), 0 < ν →
    let G := CompletionGeometryAssembly.geometryData d
    let E := openEndMap (d := d) e
    let P := ASDGeometry.Complement G
    let V : Set P := {q | q.val ∈ range E}
    ∃ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen V ∧
      (∀ q ∈ V, ∀ v w : TangentSpace (𝓡 4) q, B q v w = B q w v) ∧
      (∀ q ∈ V, ∀ v : TangentSpace (𝓡 4) q, v ≠ 0 → 0 < B q v v) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V) ∧
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : E p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := by
  intro K d e ν hν G E P V
  obtain ⟨ho, f, u, hf, hu, hcoords⟩ :=
    OriginalOpenEndInverseSplitsIntoSmoothComplementAndTime.openEndComplementCoordinates d e
  let k := endKnot (K := K) e
  let B := productTensor k (ν : ℝ) f u
  have hrecipe : endRecipe G e ν B := by
    apply pullbackRecipe G e ν f u
    · exact fun p hp => (hcoords p hp).1
    · intro p hp v
      obtain ⟨hs, ht, _⟩ := (hcoords p hp).2.2.2 v
      exact ⟨hs, ht⟩
  refine ⟨B, ho, fun q _ => productSymmetric k (ν : ℝ) f u q, ?_,
    productQuadratic k (ν : ℝ) f u ho hf hu, hrecipe⟩
  apply positiveOnImage G e B
  intro p hp
  obtain ⟨_, _, hb, hv⟩ := hcoords p hp
  exact positiveAtEndPoint G e ν hν B hrecipe p hp hb.2 (fun v => (hv v).2.2)

private theorem checkedExpected :
  ∀ {K : Representative} (d : ImmersedDisk K) (e : Bool) (ν : ℕ), 0 < ν →
    let G := CompletionGeometryAssembly.geometryData d
    let E := openEndMap (d := d) e
    let P := ASDGeometry.Complement G
    let V : Set P := {q | q.val ∈ range E}
    ∃ B : ∀ q : P, TangentSpace (𝓡 4) q →L[ℝ] TangentSpace (𝓡 4) q →L[ℝ] ℝ,
      IsOpen V ∧
      (∀ q ∈ V, ∀ v w : TangentSpace (𝓡 4) q, B q v w = B q w v) ∧
      (∀ q ∈ V, ∀ v : TangentSpace (𝓡 4) q, v ≠ 0 → 0 < B q v v) ∧
      ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℝ) ∞
        (fun t : TangentBundle (𝓡 4) P => B t.proj t.2 t.2)
        ((Bundle.TotalSpace.proj : TangentBundle (𝓡 4) P → P) ⁻¹' V) ∧
      ∀ (p : UnitS3 × Completion.PositiveTime)
        (hp : E p ∉ range (Completion.surfaceMap d))
        (v w : TangentSpace Completion.ambientEndModel p),
        B (endPoint G e p hp) (endVector G e p hp v) (endVector G e p hp w) =
          v.2 * w.2 + patchedConeInner (endKnot (K := K) e) (ν : ℝ)
            (endBoundaryPoint G e p hp)
            (endSpatialVector G e p hp v) (endSpatialVector G e p hp w) := openEndProductMetric

end KnotHolonomy.ProofExecution20261113.OriginalOpenEndCarriesTheFullPatchedProductMetric
