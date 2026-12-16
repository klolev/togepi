{{- define "gadget.image" -}}
{{ .image.repository }}:{{ .image.tag | default .root.Chart.AppVersion }}
{{- end }}
{{- define "gadget.unused" }}{{ .Values.neverRead }}{{ end }}
