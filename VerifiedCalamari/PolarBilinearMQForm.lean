import Mathlib.Tactic.Ring

namespace VerifiedCalamari.PolarBilinearMQForm

variable {R : Type*} [CommRing R]

/-- Inhomogeneous quadratic map in two variables.
Works in every commutative ring, including characteristic 2. -/
def evalMQ2 (a11 a12 a22 b1 b2 c0 x1 x2 : R) : R :=
  a11 * x1 ^ 2 + a12 * x1 * x2 + a22 * x2 ^ 2 + b1 * x1 + b2 * x2 + c0

/-- Beullens' Calamari polar form of `evalMQ2`. -/
def polarMQ2 (a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 : R) : R :=
  evalMQ2 a11 a12 a22 b1 b2 c0 (x1 + y1) (x2 + y2)
    - evalMQ2 a11 a12 a22 b1 b2 c0 x1 x2
    - evalMQ2 a11 a12 a22 b1 b2 c0 y1 y2
    + evalMQ2 a11 a12 a22 b1 b2 c0 0 0

theorem polarMQ2_closed_form (a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 : R) :
    polarMQ2 a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 =
      2 * a11 * x1 * y1 + a12 * (x1 * y2 + x2 * y1) + 2 * a22 * x2 * y2 := by
  unfold polarMQ2 evalMQ2
  ring

theorem polarMQ2_symm (a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 : R) :
    polarMQ2 a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 =
      polarMQ2 a11 a12 a22 b1 b2 c0 y1 y2 x1 x2 := by
  unfold polarMQ2 evalMQ2
  ring

theorem polarMQ2_add_left (a11 a12 a22 b1 b2 c0 x1 x2 x1' x2' y1 y2 : R) :
    polarMQ2 a11 a12 a22 b1 b2 c0 (x1 + x1') (x2 + x2') y1 y2 =
      polarMQ2 a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 +
        polarMQ2 a11 a12 a22 b1 b2 c0 x1' x2' y1 y2 := by
  unfold polarMQ2 evalMQ2
  ring

theorem polarMQ2_add_right (a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 y1' y2' : R) :
    polarMQ2 a11 a12 a22 b1 b2 c0 x1 x2 (y1 + y1') (y2 + y2') =
      polarMQ2 a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 +
        polarMQ2 a11 a12 a22 b1 b2 c0 x1 x2 y1' y2' := by
  unfold polarMQ2 evalMQ2
  ring

theorem polarMQ2_smul_left (a11 a12 a22 b1 b2 c0 s x1 x2 y1 y2 : R) :
    polarMQ2 a11 a12 a22 b1 b2 c0 (s * x1) (s * x2) y1 y2 =
      s * polarMQ2 a11 a12 a22 b1 b2 c0 x1 x2 y1 y2 := by
  unfold polarMQ2 evalMQ2
  ring

end VerifiedCalamari.PolarBilinearMQForm
