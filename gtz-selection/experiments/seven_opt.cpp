// Floating point discovery only. Each column is one first derivative.
#include <algorithm>
#include <cmath>
struct Jet {
  double v;
  double d[7];
  Jet(double x = 0) : v(x), d{} {}
};
Jet operator+(const Jet &x, const Jet &y) {
  Jet z(x.v + y.v);
  for (int i = 0; i < 7; i++)
    z.d[i] = x.d[i] + y.d[i];
  return z;
}
Jet operator-(const Jet &x, const Jet &y) {
  Jet z(x.v - y.v);
  for (int i = 0; i < 7; i++)
    z.d[i] = x.d[i] - y.d[i];
  return z;
}
Jet operator*(const Jet &x, const Jet &y) {
  Jet z(x.v * y.v);
  for (int i = 0; i < 7; i++)
    z.d[i] = x.d[i] * y.v + x.v * y.d[i];
  return z;
}
Jet invroot(const Jet &x) {
  Jet z(1 / std::sqrt(x.v));
  for (int i = 0; i < 7; i++)
    z.d[i] = -0.5 * x.d[i] * z.v * z.v * z.v;
  return z;
}
Jet cycle(const Jet *v, int degree, int length, const int *&data) {
  Jet total = 0;
  for (int j = 0; j < length; j++) {
    Jet term = *data++;
    for (int k = 0; k < degree; k++)
      term = term * v[*data++];
    total = total + term;
  }
  return total;
}
// E specifies 15 rows of seven coefficients followed by a sign. An
// unused edge has a zero sign and one unit coefficient.
extern "C" void scores(const int *data, const int *E, const int *faces, const double *x,
                       int sign, double *result) {
  Jet v[15], f[6], u[6];
  auto emit = [&](const Jet &s) {
    *result++ = s.v;
    for (double j : s.d)
      *result++ = j;
  };
  for (int i = 0; i < 15; i++) {
    double t = 0;
    for (int j = 0; j < 7; j++)
      t += E[j] * x[j];
    double factor = E[7] ? -E[7] * std::sin(t) : 1;
    v[i].v = E[7] ? E[7] * std::cos(t) : t;
    for (int j = 0; j < 7; j++)
      v[i].d[j] = E[j] * factor;
    E += 8;
  }
  for (int i = 0; i < 6; i++)
    f[i] = cycle(v, 5, 12, data);
  for (int i = 0; i < 6; i++)
    u[i] = 0.5 * cycle(v, 6, 60, data);
  Jet scale = 1.e-22;
  for (int i = 0; i < 6; i++)
    scale = scale + f[i] * f[i] + u[i] * u[i];
  Jet m = sign * invroot(scale);
  Jet s = 0;
  for (int i = 0; i < 6; i++) {
    f[i] = m * f[i];
    u[i] = m * u[i];
    s = s + f[i];
  }
  Jet L = u[0] * u[0];
  for (int j = 1; j < 6; j++)
    L = L + f[0] * f[j] * v[j - 1] * v[j - 1];
  emit(s * s - 16 * L);
  for (int i = 0; i < 6; i++)
    emit(f[i]);
  for (int i = 0; i < 6; i++) {
    Jet y = f[i] + u[i];
    emit(y.v <= 0 ? L : L - y * y);
  }
  for (int i = 0; i < 12; i++) {
    Jet a = v[*faces++], b = v[*faces++], c = v[*faces++];
    emit((a * a + b * b + c * c - 2 * a * b * c) - 1);
  }
  emit(scale);
}
